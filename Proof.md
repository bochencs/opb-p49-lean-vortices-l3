# Proof of the five completed statements

## Local identity

Write $q=u^2+v^2$ and $j_k=u\,\operatorname{Im}D_k\phi-v\,\operatorname{Re}D_k\phi$. A partial derivative in the model is evaluation of a Fréchet derivative on a constant vector. Differentiating this evaluation and using symmetry of the second derivative gives $\partial_x\partial_y f=\partial_y\partial_x f$ at the specified point. This uses only the local $C^2$ hypothesis.

The product rule for the two current components then yields, for $s=\pm1$,

$$
e=|D_x\phi+i sD_y\phi|^2+\tfrac12\bigl(B-s(1-q)\bigr)^2+sB+s(\partial_xj_2-\partial_yj_1).
$$

The proof expands the actual derivatives before applying polynomial normalization.

## Disk estimate and flux

Let $D_r$ be the closed disk and $p(\theta)=(r\cos\theta,r\sin\theta)$. For a pair of $C^1$ functions $f,g$, put $T(f,g)(x,y)=-yf(x,y)+xg(x,y)$. The key estimate `green` is

$$
\left|\int_{D_r}(\partial_xg-\partial_yf)-H(2\pi)+H(0)\right|\le 2\pi K
$$

whenever $|T(f,g)(p(\theta))-H'(\theta)|\le K$ on the open parameter interval.

The proof slices the disk horizontally and vertically. Tonelli's theorem applied separately to positive and negative parts gives the iterated integrals. A primitive on a real interval has the expected derivative by upper and lower bounds on its difference quotients. Applying the resulting fundamental theorem on each slice leaves differences of values on the two semicircles. On each quadrant the signs of both coordinates are fixed, so primitives of the boundary values can be composed with the two circle coordinates. Their sum minus $H$ has derivative bounded in absolute value by $K$. The four endpoint estimates telescope. This avoids differentiating the graph of a semicircle at its vertical tangents.

For large $r$, the vacuum condition gives $1/4\le q\le4$. Two sums of squares give

$$
|T(j_1,j_2)|^2\le r^2q\,|D\phi|^2.
$$

Covariant decay therefore gives $|T(j_1,j_2)|\le C/r$. On a large circle, differentiate the real and imaginary parts of $\phi=\rho e^{iH}$ with $H(\theta)=N\theta+\alpha(\theta)$. The terms involving $\rho'$ cancel:

$$
T(j_1,j_2)=q\bigl(H'-T(A_1,A_2)\bigr).
$$

The disk estimate bounds the flux error by $8\pi C/r$, since the periodic remainder contributes zero endpoint difference. Monotone convergence on positive and negative parts along integer radii gives $\int B=2\pi N$.

## Energy and saturation

Apply the disk estimate to $j$ with $H=0$. The integral of its curl over expanding disks tends to zero. The square density is nonnegative and bounded by $2e$, so it is integrable. Integrating the local identity on disks, passing to the limit, and choosing the specified orientation gives

$$
E=2\pi|N|+\int_{\mathbb R^2}\operatorname{squareDensity}(F,s).
$$

If equality holds, the continuous square density vanishes almost everywhere and hence everywhere because Lebesgue measure is positive on nonempty open sets. Each square vanishes separately. Conversely, the first-order equations make the square density identically zero. The orientation at $N=0$ is positive.

## Radial existence

Use the squared radius $x=r^2$ and write $f(r)=rP(x)$, $P=e^u$, $a(r)=A(x)$, $Q=x e^{2u}$. The target equations are

$$
Q'=e^{2u}(1-A),\qquad A'=\tfrac12(1-Q),\qquad 2xu'=-A.
$$

### Global initial-value family

For each $b=u(0)$, clip $xe^{2u}$ to $[-2,2]$ and set $g_u(x)=(\operatorname{clip}(xe^{2u(x)})-1)/4$. Define the averaging operator and iteration by

$$
M_n g(x)=\int_0^1 t^n g(tx)\,dt,\qquad
\mathcal T_b u(x)=b+\int_0^x M_0 g_u(y)\,dy.
$$

The source is globally Lipschitz in $u$ with constant one. If $|u-v|\le C e^{2|x|}$, the difference of the averages has the same bound. Integrating improves the constant to $C/2$. Iterating from the constant function $b$ gives geometric convergence on every compact interval, a continuous fixed point, and

$$
|u_b(x)-u_c(x)|\le 2|b-c|e^{2|x|}.
$$

Set $A(x)=-2\int_0^x g_u(y)\,dy$. The primitive identity $\int_0^x g=xM_0g(x)$ gives $A=-2xu'$ without division at zero.

### Shooting and regularity

The parameters for which $Q$ exceeds one and those for which $A$ exceeds one form open sets. They are disjoint: if one component exceeds one, there is a point where it exceeds one and the other is below one. The signs of the two derivatives keep the pair in that region thereafter, as a first-exit argument on compact intervals shows. The estimate $|u_b(x)-b|\le x$ for $x\ge0$ puts $b=2$ in the first set and $b=-20$ in the second. Connectedness of the parameter line supplies a parameter outside both.

For that parameter, $0\le Q,A\le1$ on the nonnegative half-line. Clipping is inactive there and, by continuity, throughout an open interval extending to the left of zero. The proof of $(M_n g)'=M_{n+1}g'$ uses uniform continuity of $g'$ on compact intervals to bound the difference-quotient error uniformly in $t$. Induction gives smoothness of $u,P,A$ and $B_0=-2M_0 g_u$ on this open interval. In particular $A=xB_0$ with a smooth coefficient.

### Decay, the origin, and energy

Both $Q$ and $A$ are nondecreasing. Integrating the lower bound on $A'$ up to $x$, then the lower bound on $Q'$ over $[x/2,x]$, gives

$$
x(1-Q(x))\le2,\qquad x(1-A(x))\le16\quad(x\ge8).
$$

With $x=X^2+Y^2$, define the plane field by

$$
\phi=P(x)(X+iY),\qquad (A_1,A_2)=B_0(x)(-Y,X).
$$

These formulas have no singular denominator. Direct differentiation gives $D_1\phi=P(1-A)$, $D_2\phi=iP(1-A)$, and magnetic field $1-Q$, including at the origin. The bounds give the vacuum limit and the required covariant decay. The circle phase is exactly $\theta$.

Finally, the boundary tangential components of the potential and current are $A$ and $Q(1-A)$, respectively. The disk estimate with zero error evaluates their curl integrals. The magnetic field and energy density are nonnegative; the finite limits of their disk integrals prove integrability by monotone convergence. The saturation theorem now gives $E=2\pi$.

## Open statement

`prescribed_zeros` requires existence for each finite nonempty multiset, smooth local factorizations at all zeros, and uniqueness up to a global smooth gauge. The radial shooting argument treats the centered degree-one field.
