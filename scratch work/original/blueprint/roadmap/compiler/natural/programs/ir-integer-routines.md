# Signed integer routines

An integer $z$ is *represented* by a pair of registers $(\sigma,\mu)$ when $\mu=|z|$ and
$\sigma=[z<0]$; the representation is *normalized*: zero has $\sigma=0$, so each integer has
exactly one representation. There are statements of the ideal register language,
parameterized by the registers of their operands and results and, except for the constant and
the flags, by a temporary base $t$ (they use the registers $t,t+1,\dots$ as temporaries), for:
decoding the natural $n$ held in a register $c$ into the representation of
$\operatorname{dec}(n)$ ($\sigma=n\bmod2$, $\mu=\lfloor(n+\sigma)/2\rfloor$); an
integer constant; copying; negation; absolute value; addition; subtraction;
multiplication; the natural quotient $\lfloor|z_1|/|z_2|\rfloor$ and remainder
$|z_1|\bmod|z_2|$; an assignment with natural value (such as $|z_1|\cdot|z_2|$) written into
a signed result; and the flags $[z_1<z_2]$ and $[z_1=z_2]$. For each routine with a signed
result: if the operand and result registers lie below $t$ (for the quotient, the remainder and
the assignment with natural value, only the result registers; for the constant, no such
condition, and $t$ is arbitrary), the two result registers are distinct, and in the starting
file the operand pairs represent integers $z_1,z_2$ (the assignment with natural value has no
operand pairs; its result is the value of its right-hand side in the starting file), the
statement terminates normally, the result pair represents the corresponding integer
($\operatorname{dec}(n)$, $z_1$, $-z_1$, $|z_1|$, $z_1+z_2$, $z_1-z_2$, $z_1z_2$, ...), and every
register below $t$ other than the two result registers is unchanged. Results may alias
operands. For the flags: if the flag register differs from the operand registers and the
operand pairs represent $z_1,z_2$, the statement is *plain* (built from assignments by
sequencing and conditionals), and in the file obtained by performing its assignments in order,
each conditional taking the branch its test selects, the flag is $1$ if the relation holds and
$0$ otherwise and every other register is unchanged; a plain statement terminates normally
with the file so obtained.

These routines compile statements over integer variables (assignments of an integer
constant, a copy, $-z_1$, $|z_1|$, $z_1+z_2$, $z_1-z_2$, $z_1z_2$, the natural quotient and
remainder, $|z_1|+|z_2|$, $|z_1|\mathbin{\dot-}|z_2|$ and $|z_1|\cdot|z_2|$; $\mathbf{skip}$;
sequencing; conditionals on $z_1<z_2$ or $z_1=z_2$, which compute the flag into a temporary and
branch on it; conditionals on $|z_1|<|z_2|$ or $|z_1|=|z_2|$, which branch on the magnitude
registers; loops while $|z_1|<|z_2|$; $\mathbf{accept}$ and $\mathbf{reject}$), integer variable
$k$ being held in the pair $(o+2k,o+2k+1)$ for an offset $o$: if every variable occurring
is below $K$ and $o+2K\le t$, and the pairs of the variables below $K$ represent an integer
environment, the compiled statement has the outcome of the integer statement, and on
normal termination the pairs represent the final environment.

**Proof sketch.** Each routine is a case split on the signs with natural arithmetic on the
magnitudes: for addition, equal signs add magnitudes, opposite signs subtract the smaller
magnitude from the larger and take the sign of the larger, and a zero result gets
$\sigma=0$; multiplication multiplies magnitudes and sets $\sigma=\sigma_1\oplus\sigma_2$ unless the
product is zero. Each routine is plain, so it terminates normally with the file obtained by
performing its assignments, and each case is verified by arithmetic in $\mathbb Z$ on that file;
aliasing is handled by computing into temporaries first. Subtraction negates the second operand
into the pair $(t,t+1)$ and then adds, with temporaries from $t+2$; the quotient and remainder
are assignments with natural value. The claim about compiled statements is proved by induction
on the derivation of the integer statement's outcome: an assignment by its routine, a test of
$z_1<z_2$ or $z_1=z_2$ by its flag, and a test or loop on magnitudes by the magnitude registers
directly.

## Depends on

- [The ideal register language](structured-programs.md)
- [The signed encoding of integers](../precision/signed-encoding.md)

## Sources

- [Section 10.3 precision IR](../../../../sources/compiler-natural-locators.md#section-103-precision-ir)
- [Section 10 reference program and IR](../../../../sources/compiler-natural-locators.md#section-10-reference-program-and-ir)
