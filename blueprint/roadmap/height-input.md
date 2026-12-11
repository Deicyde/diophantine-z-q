# The height input

The construction uses one instance of the manuscript's six-contact height estimate (its Theorem 4.1), the
[minimal height hypothesis](multiplication/certificate/six-contact-min.md): for every rational $u$ outside the six contact values,
$h(u)\le H_6(D)\,M_{S_{\rm mul}}(u)^{24}$, with an explicit constant. The two routes to the main theorem
both use this estimate.

**The height decomposition.** Lean derives the estimate from open literature statements using the
structure of the proof of Theorem 4.1. The inputs are published theorems and consequences of published
theorems, covering Shimura curves, abelian varieties, Néron models, Faltings heights, $p$-adic Hodge theory
and modular forms. The chapter records their exact forms, sources and reading status, and is regenerated
after each fold by `scripts/one_proof/vault_chapter/gen.py`.
[Height-decomposition chapter](height-decomposition/README.md)

**The $j$-form.** The hypothesis may also be assumed as a bound on the height of the Hauptmodul value (not a
published theorem), from which [the minimal form is proved](main/j-form/README.md).

**Another way to a height estimate.** A separate project, nasqret/z-in-q-lean, reaches a six-contact height
estimate with an unknown constant through von Känel's bound. Its constant is not explicit, so it cannot give
the minimal height hypothesis or the bounds of Theorem 1.1 ([a note on it](height-von-kanel-note.md)).
