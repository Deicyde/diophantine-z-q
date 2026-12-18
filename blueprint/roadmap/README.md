---
open_statements: allowed
---

# Z is Diophantine in Q

## Current priority

First prove the qualitative Diophantine definition and rational Hilbert 10
undecidability. Apply *abc* to the six contacts and supply the resulting
height bound to the existing adjustable assembly. The class-number
positive-rank implication and the integer H10 input are the remaining
arithmetic and computability steps. [Qualitative route](main/qualitative/README.md)

Bhargava and Burungale's split-sextic proof shares the positive-rank
implication and has its own square-denominator, squaring and interval
arguments. [Bhargava–Burungale route](main/abc/README.md)

## The frozen theorem

Theorem 1.1 of the 11/5 manuscript *ℤ is Diophantine in ℚ* asserts the existence of
an integer polynomial in 292,890,231,905 variables, of degree below $2\uparrow\uparrow 7$
and with coefficients below $2\uparrow\uparrow 8$, whose rational zero projection to the
first variable is exactly $\mathbb Z$.

Lean checks the polynomial's construction, finite computations and size bounds. The proof
that its zero projection is $\mathbb Z$ uses the six-contact height estimate and pole completeness.
[The construction](construction.md)

```mermaid
flowchart TD
  T["Theorem 1.1, the frozen target"]
  C["The construction: proved"] --> T
  H["Height input: the minimal height hypothesis"] --> T
  P["Pole input"] --> T
  HD["The height decomposition from literature inputs"] --> H
  PE["Elliot's route: Theorem 5.2 from Theorem 5.3"] --> P
  PK["The congruent-number route: certified rank"] --> P
```

## Status by route

### Elliot's manuscript route

`ZInQ.OneProof.frozenTarget` on `main` proves the target from open statements for the two
inputs. The statement register gives the current list with Lean types, sources and ratings.
[The main theorem](main/main-theorem.md) · [Open statements on main](https://github.com/Deicyde/diophantine-z-q/blob/main/docs/one-proof/OPEN.md)

- **Height.** Lean derives the required instance of Theorem 4.1 from open literature
  statements. The generated chapter gives their current count and tracks the remaining
  published statements and consequences. [Height decomposition](height-decomposition/README.md)
- **Pole completeness.** Lean proves Theorem 5.2 through the manuscript's simultaneous
  2-descent on the curves $E_\ell:y^2=x(x-\ell)(x+3\ell)$. The proof assumes Theorem 5.3
  (`hRC`), Cassels' Theorem 1.1 and the three results of Ligozat, Atkin–Li and
  Gross–Zagier that supply a point of infinite order on each analytic-rank-one curve.
  [Theorem 5.2 from Theorem 5.3](pole-completeness-from-5-3/README.md)
- **Theorem 5.3.** The restricted-converse chapter identifies the remaining manuscript
  arguments, including determinant clearing at the manuscript's actual data, and
  tracks the 14 literature inputs still needing source work or reductions.
  [Current status of Theorem 5.3](restricted-converse/README.md#current-status)

### The congruent-number route

The headline at `route-k-final` uses a variant of the pole polynomial for the curves
$C_\ell:y^2=x(x-\ell)(x+\ell)$. It assumes the minimal height estimate, reading A of
Tian–Yuan–Zhang's Theorem 3.5(2) and an input derived from Gross–Zagier with an auxiliary
field and modularity. The last two give the certified rank hypothesis used for
pole completeness. A published statement matching reading A remains unresolved.
[The theorem at route-k-final](main/main-theorem-reading-a-gross-zagier.md)

## How to read this book

Chapter overviews explain how their results fit into the proof. Individual statement pages
name their prerequisites and give the Lean declaration where one exists. The coverage
contract maps each manuscript section to its roadmap pages. [Coverage](../coverage/README.md)

## Chapters

### Target and headlines

- [The abc route following Bhargava and Burungale](main/abc/README.md)
- [The statements of the main theorem](statements/README.md)
- [The main theorem and its hypotheses](main/README.md)

### The construction

- [Overview: the polynomial and why its zeros project to ℤ](construction.md)
- [The generator curve and its point codes](curve/README.md)
- [The finite specification of the polynomial](syntax/README.md)
- [The elliptic model of integer indices](model/README.md)
- [Multiplication and the finite false-triple guard](multiplication/README.md)
- [Exact precision computation and polynomial compilation](compiler/README.md)
- [The outer recipes and their translation](recipe-translation/README.md)
- [Assembly and the ordinary-value relation](assembly/README.md)
- [The cutoff and polynomial size](size/README.md)
- [Primes in arithmetic progressions](progressions/README.md)
- [Long progressions of good primes replace the prime pattern (route AP)](route-ap/README.md)

### The height input

- [Overview: the height input](height-input.md)
- [The minimal height hypothesis from the literature](height-decomposition/README.md)
- [An ineffective height estimate through von Känel's bound (nasqret/z-in-q-lean)](height-von-kanel-note.md)

### The pole input

- [Overview: the pole input](pole-input.md)

#### Elliot's route

- [Pole completeness from the restricted converse (Theorem 5.2 from Theorem 5.3)](pole-completeness-from-5-3/README.md)
- [The restricted converse (Theorem 5.3)](restricted-converse/README.md)

#### The congruent-number route

- [Pole completeness from certified rank](route-k/README.md)
- [The explicit system is the 2-Selmer group (Proposition 0)](selmer/README.md)
- [The row-5b determinant](rank-5b/README.md)
- [Rédei's formula for the 4-rank of class groups](redei/README.md)
- [The rank hypothesis as positive rank](rank/README.md)
