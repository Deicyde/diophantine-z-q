# A natural-witness polynomial for the index test

There is an integer polynomial in four input variables and finitely
many witness variables whose natural zeros express the acceptance
condition of the short-interval program.

**Proof sketch.** Apply packed-history compilation with the four signed-part
inputs. The program validity and acceptance specification ensure that
a natural witness exists exactly for an accepted tuple.

## Depends on

- [The decision program on indices](../interval-program.md)

## Proof depends on

- [The compiled circuit of a register machine](../../../../compiler/natural/packed/register-machine-polynomial.md)

## Sources

- [From a decidable relation on indices to T in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
