module
import Lean
import all Lean.Util.CollectAxioms

open Lean Meta

structure AuditInput where
  sysroot : String
  paths : Array String
  modules : Array String
  roots : Array String
  changed : Array String
  providers : Array String
  fields : Array (String × String)
  deriving FromJson

def isProject (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  return (`ConstrainedGinibre).isPrefixOf env.header.moduleNames[idx.toNat]!

def category : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quotient"

def audit (data : AuditInput) : MetaM Json := do
  let env ← getEnv
  let mut queue := data.roots.map String.toName
  let mut visited : NameSet := {}
  let mut entries := #[]
  let mut roots := #[]
  let mut applications := #[]
  let mut projectTheorems := #[]
  let mut projectAxioms := #[]
  let mut providers := #[]
  for (n,ci) in env.constants.map₁ do
    if isProject env n then
      if ci.isTheorem then projectTheorems := projectTheorems.push n.toString
      if ci.isAxiom then projectAxioms := projectAxioms.push n.toString
  for name in data.providers do
    let ci ← getConstInfo name.toName
    let some term := ci.value? (allowOpaque := true) | throwError "missing provider body: {name}"
    let usage ← forallTelescope ci.type fun xs _ => do
      let body := term.beta xs
      xs.mapM fun x => do
        let d ← x.fvarId!.getDecl
        return Json.mkObj [("name",toJson d.userName.toString),("prop",toJson (← isProp d.type)),
          ("occurs",toJson (body.containsFVar x.fvarId!))]
    providers := providers.push (name,toJson usage)
  let ext := exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  let axSets := CollectAxioms.runM (env.setExporting false) <| queue.mapM fun root =>
    CollectAxioms.collectAndGet (fun e c => if isProject e c then none else ext.find? e c) root
  for root in queue, axs in axSets do
    let ci ← getConstInfo root
    if root == `Stage10B.fullRate_translation_bounds_of_moment then
      let old ← getConstInfo `ConstrainedGinibre.Conditional.fullRate_translation_bounds
      forallTelescope old.type fun xs result => do
        let kept ← xs.filterM fun x => do
          let ty ← inferType x
          return ![ `ConstrainedGinibre.NewtonianDensityPrinciple,
                    `ConstrainedGinibre.QuadraticFrostmanPrinciple,
                    `ConstrainedGinibre.ClosedGaussianUniquenessPrinciple ].any ty.isConstOf
        unless kept.size + 3 == xs.size do throwError "unexpected Stage 9 binder list"
        unless ← isDefEq ci.type (← mkForallFVars kept result) do
          throwError "Stage 9 translation bound changed after dropping unused fields"
    if data.changed.contains root.toString then
      let original := Name.str `ConstrainedGinibre.Conditional root.getString!
      let oi ← getConstInfo original
      forallTelescope oi.type fun xs result => do
        let kept ← xs.filterM fun x => do
          let ty ← inferType x
          return ![`ConstrainedGinibre.QuadraticFrostmanPrinciple, `ConstrainedGinibre.ClosedGaussianUniquenessPrinciple, `ConstrainedGinibre.CauchyDensityPrinciple, `ConstrainedGinibre.NewtonianDensityPrinciple, `ConstrainedGinibre.DbarWeylPrinciple, `ConstrainedGinibre.EllipseCauchyPrinciple, `ConstrainedGinibre.AnnularArgumentPrinciple, `ConstrainedGinibre.ContinuousRemovalPrinciple, `ConstrainedGinibre.GaussianWZPrinciple, `ConstrainedGinibre.GinibreEigenvalueLawPrinciple].any ty.isConstOf
        let vals ← xs.mapM fun x => do
          let t ← inferType x
          if t.isConstOf `ConstrainedGinibre.QuadraticFrostmanPrinciple then return mkConst `Stage10B.frostman
          if t.isConstOf `ConstrainedGinibre.ClosedGaussianUniquenessPrinciple then return mkConst `Stage10B.gaussianUnique
          if t.isConstOf `ConstrainedGinibre.CauchyDensityPrinciple then return mkConst `Stage10C.cauchyDensity
          if t.isConstOf `ConstrainedGinibre.NewtonianDensityPrinciple then return mkConst `Stage10C.newtonianDensity
          if t.isConstOf `ConstrainedGinibre.DbarWeylPrinciple then return mkConst `Stage10C.dbarWeyl
          if t.isConstOf `ConstrainedGinibre.EllipseCauchyPrinciple then return mkConst `Stage10D.ellipseCauchy
          if t.isConstOf `ConstrainedGinibre.AnnularArgumentPrinciple then return mkConst `Stage10D.Annulus.annularArgument
          if t.isConstOf `ConstrainedGinibre.ContinuousRemovalPrinciple then return mkConst `Stage10D.Removal.continuousRemoval
          if t.isConstOf `ConstrainedGinibre.GinibreEigenvalueLawPrinciple then return mkConst `Stage10E.ginibreLaw
          if t.isConstOf `ConstrainedGinibre.GaussianWZPrinciple then return mkConst `Stage10F.gaussianWZ
          return x
        unless ← isDefEq ci.type (← mkForallFVars kept (result.replaceFVars xs vals)) do
          throwError "binder or result mismatch in {root}"
      let some v := ci.value? (allowOpaque := true) | throwError "no wrapper body {root}"
      let args ← lambdaTelescope v fun xs body => do
        let b := body.consumeMData
        let expected := if root.getString! == "fullRate_translation_bounds" then `Stage10B.fullRate_translation_bounds_of_moment else original
        unless b.getAppFn.constName? == some expected do throwError "unexpected callee at {root}"
        let mut supplied := #[]
        let mut i := 0
        for arg in b.getAppArgs do
          let t ← inferType arg
          let required :=
            if t.isConstOf `ConstrainedGinibre.QuadraticFrostmanPrinciple then some `Stage10B.frostman
            else if t.isConstOf `ConstrainedGinibre.ClosedGaussianUniquenessPrinciple then some `Stage10B.gaussianUnique
            else if t.isConstOf `ConstrainedGinibre.CauchyDensityPrinciple then some `Stage10C.cauchyDensity
            else if t.isConstOf `ConstrainedGinibre.NewtonianDensityPrinciple then some `Stage10C.newtonianDensity
            else if t.isConstOf `ConstrainedGinibre.DbarWeylPrinciple then some `Stage10C.dbarWeyl
            else if t.isConstOf `ConstrainedGinibre.EllipseCauchyPrinciple then some `Stage10D.ellipseCauchy
            else if t.isConstOf `ConstrainedGinibre.AnnularArgumentPrinciple then some `Stage10D.Annulus.annularArgument
            else if t.isConstOf `ConstrainedGinibre.ContinuousRemovalPrinciple then some `Stage10D.Removal.continuousRemoval
            else if t.isConstOf `ConstrainedGinibre.GinibreEigenvalueLawPrinciple then some `Stage10E.ginibreLaw
            else if t.isConstOf `ConstrainedGinibre.GaussianWZPrinciple then some `Stage10F.gaussianWZ
            else none
          if let some r := required then
            unless arg.isConstOf r do throwError "unsupplied field in {root}"
            supplied := supplied.push r.toString
          else
            unless xs[i]? == some arg do throwError "old parameter changed in {root} at {i}"
            i := i + 1
        unless i == xs.size && !supplied.isEmpty do throwError "wrapper arity mismatch {root}"
        return supplied
      applications := applications.push (root.toString,toJson args)
    let binders ← forallTelescope ci.type fun xs _ => xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return Json.mkObj [("name",toJson d.userName.toString),("mode",toJson (reprStr d.binderInfo)),
        ("type",toJson (← ppExpr d.type).pretty),("prop",toJson (← isProp d.type))]
    roots := roots.push (root.toString,Json.mkObj [("axioms",toJson (axs.map toString)),
      ("binders",toJson binders),("type",toJson (← ppExpr ci.type).pretty)])
  while let some n := queue.back? do
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    let ci ← getConstInfo n
    let moduleName := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    let refs := ci.type.getUsedConstants.filter (isProject env)
    let v := ci.value? (allowOpaque := true)
    let body := v.map (fun e => e.getUsedConstants.filter (isProject env)) |>.getD #[]
    let mut hits := #[]
    if let some e := v then
      for (s,f) in data.fields do
        let structName := s.toName
        if (e.find? fun x => match x with
          | .proj t idx _ => t == structName && idx == 0
          | _ => false).isSome then hits := hits.push (s ++ "." ++ f)
    entries := entries.push (n.toString,Json.mkObj [("module",toJson moduleName.toString),
      ("kind",toJson (category ci)), ("bodyPresent",toJson v.isSome),
      ("typeHash",toJson (toString (hash ci.type))), ("valueHash",toJson (v.map (fun e => toString (hash e)))),
      ("typeRefs",toJson (refs.map toString)), ("valueRefs",toJson (body.map toString)),
      ("primitive",toJson hits)])
    queue := queue ++ refs ++ body
  return Json.mkObj [("applications",Json.mkObj applications.toList),("roots",Json.mkObj roots.toList),("nodes",Json.mkObj entries.toList),
    ("providerBinderUsage",Json.mkObj providers.toList),
    ("projectTheorems",toJson projectTheorems),("projectAxioms",toJson projectAxioms)]

public def main (args : List String) : IO Unit := do
  let [config] := args | throw <| IO.userError "expected a JSON file"
  let spec ← IO.ofExcept <| Json.parse (← IO.FS.readFile config) >>= fromJson? (α := AuditInput)
  initSearchPath spec.sysroot (spec.paths.toList.map System.FilePath.mk)
  let imports := spec.modules.map fun m => ({module := m.toName, importAll := true} : Import)
  let env ← importModules imports {}
    (loadExts := false) (level := .private)
  let ctx : Core.Context := {fileName := "KernelScan", fileMap := default, maxHeartbeats := 0}
  let (result, _) ← (audit spec).run' {} {} |>.toIO ctx {env}
  IO.println result.compress
