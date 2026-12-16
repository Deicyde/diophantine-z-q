# An exact short-interval decision procedure in the ideal language

There is a total program in the ideal register language that accepts
four natural inputs $(n^+,n^-,m^+,m^-)$ exactly when the signed
differences $n=n^+-n^-$ and $m=m^+-m^-$ are nonzero and pass the
conditions of $T_{C_0}$ at $([n]P_0,[m]P_0)$.

**Proof sketch.** Form the signed differences, rejecting a zero index.
Compute the two multiples and extract $(u,a,b)$ and the reduced
numerator. Each point is nonzero by cyclicity. Accept precisely
when both interval tests accept. Allocate disjoint slots for
their inputs and temporaries and use the specifications of the
component routines to prove the acceptance equivalence.

## Depends on

- [The index conditions for the interval relation](../interval-relation.md)

## Proof depends on

- [Computing signed multiples](signed-multiples.md)
- [Computing the interval coordinates](coordinates.md)
- [The integer in the interval](contains-integer.md)
- [The length test](length-test.md)
- [Signed integer register routines](../../../../compiler/natural/programs/ir-integer-routines.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
