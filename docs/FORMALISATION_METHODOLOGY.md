# Formalisation methodology

The author specified the mathematical claims and approved individual versions of their Lean statements. Each approved declaration has an owner module, source SHA-256 and a record of its kernel expression. Auditors read the mathematical sources and examined the quantifiers, carriers, endpoints, multiplicity and normalisation. The separate machine checks compare expressions, traverse the dependencies of a proof and type-check consumer examples.

OpenAI’s Codex assisted with implementation and separate audits of the frozen statements, using Scott Armstrong’s Lean AutoFormalization skills at revision `ad66167fc8997111c3e227a50bdbca622ce69d20`. These were AI-assisted audits. Human peer review is a separate process. [Armstrong’s skills at the revision used](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20)

The distribution audit compiled all project modules from source on Windows, compared the resulting declaration types and proof bodies with the prior audited environment and exercised the public theorem interfaces. [Verification evidence](VERIFICATION_SUMMARY.md)

Conditional interfaces used during development still appear in the import tree. Their closed implementations supply the mathematical principles at public use sites. At a consumer, support conditions, integrability and probability mass remain genuine mathematical hypotheses wherever the approved type requires them. The Lean kernel checks a derivation relative to its declared type and axioms. The comparisons with the source and intended domains address the interpretation of that type. [Definitions and domains](MATHEMATICAL_DOMAINS.md) · [Verification](VERIFICATION_SUMMARY.md)
