# The chord estimate in a formal neighbourhood

Let $K$ be a field, $v$ a valuation on $K$ with values in $\mathbb Z\cup\{\infty\}$, $A\in K$
with $v(A)\ge0$, and $k\ge1$ an integer. For an affine point $P=(x,y)$ of $y^2=x^3+Ax$ with
$y\ne0$ write $z(P)=-x/y$ and $\omega(P)=-1/y$. Let $P_1,P_2$ be such points with
$v(z(P_i))\ge k$ and $v(\omega(P_i))\ge3k$, and with $P_1+P_2$ affine. Then $P_1+P_2$ has
nonzero ordinate, $v(z(P_1+P_2))\ge k$ and $v(\omega(P_1+P_2))\ge3k$, and there is a line
$\omega=\lambda z+\nu$ in the $(z,\omega)$-plane passing through $P_1$ and $P_2$ with
$v(\lambda)\ge2k$, $v(\nu)\ge3k$ and

$$z(P_1+P_2)=z(P_1)+z(P_2)+\frac{2A\lambda\nu}{1+A\lambda^2},\qquad
v\bigl(z(P_1+P_2)-z(P_1)-z(P_2)\bigr)\ge5k .$$

**Proof sketch.** Write $P_i=(x_i,y_i)$, $z_i=z(P_i)$ and $\omega_i=\omega(P_i)$. Dividing
$y_i^2=x_i^3+Ax_i$ by $-y_i^3$ gives $\omega_i=z_i^3+Az_i\omega_i^2$, and a point $(x,y)$ with
$y\ne0$ lies on the line $\omega=\lambda z+\nu$ exactly when $\lambda x-\nu y=1$. Since
$P_1+P_2$ is affine, the two points are not of the form $(x,y),(x,-y)$.

*Case $x_1=x_2$.* Then $y_1=\pm y_2$, so $y_1=y_2$ and $P_1=P_2$; also $2\ne0$ in $K$, since
otherwise $y_1=-y_1$. Put

$$\lambda=\frac{3z_1^2+A\omega_1^2}{1-2Az_1\omega_1},\qquad \nu=\omega_1-\lambda z_1 ;$$

the denominator is a unit because $v(2Az_1\omega_1)\ge4k\ge1$, so $v(\lambda)\ge2k$ and
$v(\nu)\ge3k$. With $D=y_1^2-2Ax_1$, which is nonzero as $1-2Az_1\omega_1=D/y_1^2$, one has
$\lambda=(3x_1^2+A)/D$ and, by the curve equation, $\nu=2y_1/D\ne0$. So $\lambda x-\nu y=1$ is
the tangent at $P_1$, of slope $(3x_1^2+A)/(2y_1)$.

*Case $x_1\ne x_2$.* Then $z_1\ne z_2$: if $z_1=z_2$, subtracting the two curve equations gives
$(\omega_1-\omega_2)\bigl(1-Az_1(\omega_1+\omega_2)\bigr)=0$, and the second factor is nonzero
because $v(Az_1(\omega_1+\omega_2))\ge4k\ge1$; so $\omega_1=\omega_2$, hence $y_1=y_2$ and
$x_1=x_2$. Put

$$\lambda=\frac{\omega_2-\omega_1}{z_2-z_1}=
\frac{z_1^2+z_1z_2+z_2^2+A\omega_2^2}{1-Az_1(\omega_1+\omega_2)},\qquad \nu=\omega_1-\lambda z_1 ,$$

where the second expression also comes from subtracting the curve equations and its denominator
is a unit for the same reason; so $v(\lambda)\ge2k$ and $v(\nu)\ge3k$. With $D=x_1y_2-x_2y_1$,
which is nonzero as $z_1\ne z_2$, one has $\lambda=(y_2-y_1)/D$ and $\nu=(x_2-x_1)/D\ne0$. So
$\lambda x-\nu y=1$ is the chord through $P_1$ and $P_2$, of slope $(y_1-y_2)/(x_1-x_2)$.

*The third point.* In both cases $P_1$ and $P_2$ lie on $y=\ell x+c$, where $\ell=\lambda/\nu$ is
the slope used by the group law and $c=-1/\nu$. The addition formulas give $P_1+P_2=(x_3,y_3)$
with $x_3=\ell^2-x_1-x_2$ and $-y_3=\ell x_3+c$. The cubic $x^3+Ax-(\ell x+c)^2$ equals
$(x-x_1)(x-x_2)(x-x_3)$, and comparing coefficients gives, besides $x_1+x_2+x_3=\ell^2$, Vieta's
relations $x_1x_2+x_1x_3+x_2x_3=A-2\ell c$ and $x_1x_2x_3=c^2$. As $(x_3,-y_3)$ lies on the
line, $\lambda x_3+\nu y_3=1$. If $y_3=0$ this gives $v(x_3)=-v(\lambda)\le-2k$, while the curve
equation gives $x_3^2=-A$, so $2v(x_3)=v(A)\ge0$; hence $y_3\ne0$. Put $z_3=z(P_1+P_2)$. Since
$v(A\lambda^2)\ge4k$, $1+A\lambda^2$ is a unit and $A\ell^2+c^2=(1+A\lambda^2)/\nu^2\ne0$.
Clearing denominators, the three relations among $x_1,x_2,x_3$ and the line equations
$y_i=\ell x_i+c$, $-y_3=\ell x_3+c$ give

$$z_3-z_1-z_2=\frac{2A\ell}{A\ell^2+c^2}=\frac{2A\lambda\nu}{1+A\lambda^2},$$

the second equality by substituting $\ell=\lambda/\nu$ and $c=-1/\nu$. Since $v(2A\lambda\nu)\ge5k$,
this gives $v(z_3-z_1-z_2)\ge5k$; then $v(z_3)\ge k$ because $v(z_i)\ge k$, and
$\omega(P_1+P_2)=\lambda z_3-\nu$ gives $v(\omega(P_1+P_2))\ge3k$.

## Depends on

None.

## Sources

- [Local conventions](../../../sources/multiplication-locators.md#local-conventions)
- [Silverman](../../../sources/multiplication-locators.md#silverman)
