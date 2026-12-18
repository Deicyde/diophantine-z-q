# An ineffective height estimate through von Känel's bound

[nasqret/z-in-q-lean](https://github.com/nasqret/z-in-q-lean) is a separate Lean project on the same theorem,
described in fork issue #104. It builds on the congruent-number route: it pins a commit of
elliotglazer/diophantine-z-q that contains that route's Lean. This note describes its `main` branch at
commit `de33a32dc` (2026-11-18), whose twelve hypotheses are two on elliptic curves and rank and ten for
the height estimate below.

Besides a theorem that assumes the minimal height hypothesis with its exact constants (as fork issue #104
records), it proves a qualitative theorem: some integer polynomial has rational zero projection to its first
variable exactly $\mathbb Z$, with no bound on its number of variables, its degree or its coefficients. For that theorem it
derives a six-contact height estimate with an unknown constant from ten statements, among them results on
Prym varieties, Guitart's descent, cluster pictures, Serre–Tate theory and von Känel's bound. Its own
documentation says that several of its hypotheses still have to be identified with their published
constructions.

The estimate gives existence of a coefficient for the qualitative theorem.
The first milestone uses the same polynomial assembly with the six-contact
estimate from *abc*. The fixed coefficients of the frozen theorem are tracked
in the height-decomposition chapter.
[Qualitative route](main/qualitative/README.md) · [Frozen height decomposition](height-decomposition/README.md)
