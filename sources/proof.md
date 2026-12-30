# Which linear data preserve contractibility of drawing spaces?

We prove the full statement in target.md. We regard the fibration as a
map to $B$ with its subspace topology. Throughout, orient the abstract disk
so its positive boundary order is $b_1,\ldots,b_m$. Write $[p,q,r]$ for
$\det(q-p,r-p)$, and $h(u)=\max_{p\in P}\langle u,p\rangle$.
Write $f_u(z)=\sum_l\langle u_l,z_l\rangle$. Membership $u\in U$ means
precisely that $f_u=\lambda L$ for some linear functional $\lambda$.

## 1. From an abstract disk to harmonic drawings

We give a proof of the convex-combination embedding theorem needed here
directly on the abstract complex. In particular, we will account for
collinear boundary vertices in the strict area inequality.

### Disk facts

The link of an interior vertex is a cycle and that of a boundary vertex
is a path with ends its boundary neighbours. Each interior edge is in two
triangles and each boundary edge in one. To recall why, a finite complex
homeomorphic to a disk is pure of dimension two by local dimension at
interior points of maximal simplices. At an open edge the local model is
a book of half-disks. With $d$ pages its link there consists of $d$ arcs
joining two points, of first Betti number $d-1$. This number is the
local second homology rank (the neighbourhood is a cone, puncturing it
retracts to the link), hence one in the interior and zero on the boundary.
This gives the stated incidences. At a vertex the link is connected
because small punctured disk or half-disk neighbourhoods are connected
and meet every incident sector. Its vertex degrees are the corresponding
edge incidences, giving the cycle or path. Triangles are connected by
edge adjacency since those incident to each vertex are so linked, and
the complex is connected.

We use $n\ge1$ and absence of dividing edges. A triangle with three
boundary vertices would have three boundary edges and thus would be the
whole complex. So every triangle contains an interior vertex and every
boundary vertex has an interior neighbour. The graph on $I$ is connected.
Indeed, along an edge adjacency chain the nonempty cliques of interior
vertices of successive triangles overlap, since a shared edge has an
interior end.

### Positive walks

A walk $q$ assigns to each interior vertex $i$ positive probabilities
$q_{ij}$ on **all** neighbours $j$, summing to one. Use zero off the
neighbour set. Put $Q=q_{I,I}$ and $C=q_{I,\partial V}$ where $\partial V$
is the boundary vertex set. Given boundary values $f_\partial$, extend
by $f_i=\sum_j q_{ij}f_j$. A minimum below all boundary values propagates
from an interior minimizer to every neighbour, and along a path to the
boundary, a contradiction. Apply this also to $-f$. The square homogeneous
system with zero boundary has trivial kernel, so the extension exists
uniquely and is given by
$$H=(1-Q)^{-1}C,\qquad f_I=Hf_\partial.$$
Extend $H$ by identity rows on the boundary. The rows sum to one by
constant extension. For a column the minimum principle gives nonnegativity.
An interior zero would propagate through the whole interior graph and
then to the boundary vertex where the column equals one. Thus all
interior rows are strictly positive. Matrix inversion gives continuity.
This is also the absorption matrix, since a walk can reach the boundary
from each interior vertex with a uniformly positive chance within a
fixed finite number of steps, by finiteness. Conditioning on the first
step gives the same system.

### Three paths from a face

For each oriented triangle $(a,b,c)$ there exist three vertex-disjoint
paths, one from each of $a,b,c$, ending at distinct boundary vertices
whose positions are noncollinear. The paths stop on first reaching
the boundary and may have length zero.

First, deleting any set of at most two vertices leaves a path from a
remaining triangle vertex to a remaining boundary vertex. If two boundary
vertices are deleted, use an interior triangle vertex, the connected
interior graph and an interior neighbour of a remaining boundary vertex.
Otherwise the remaining graph is connected. Delete a boundary vertex
first if required, routing through its link path to bypass it. To delete
an interior vertex bypass it along its link cycle, which stays connected
even with the previously deleted vertex missing. This works also for
two successive interior deletions.

For completeness split each vertex into an entrance and exit with a
unit capacity arc between them. Use capacity three on the arcs from
each exit to neighbouring entrances, from a source to the three specified
entrances, and from boundary exits to a sink. Start with zero flow.
While a path of unused forward or cancellable reverse capacity exists
from source to sink, augment one unit along a simple such path. If
stopped below three, the reachable vertices in this residual graph
define a cut with forward arcs saturated and reverse flow zero, hence
capacity less than three by flow conservation. Its forward arcs are
at most two vertex arcs. Deleting those vertices contradicts the
preceding paragraph. Thus three units exist. Following positive arcs
and discarding cycles decomposes them into three paths, vertex-disjoint
by the unit arcs. Truncate at the first boundary visits.

If the three endpoints are collinear, their line supports $P$ (the
middle point has a supporting line which must contain the other two).
From a boundary point off that line go via an interior neighbour and
the connected interior graph to an interior vertex of one of the paths.
Such a vertex exists because the triangle has one. Stop at the first
contact with the paths, and replace the contacted path's tail there by
this new route in reverse. The three paths still have the required
disjointness and now their endpoints are noncollinear.

For **any** such disjoint paths, their endpoints occur in the cyclic
order of the starts. To see this in the abstract disk, join a point
inside the face by straight spokes in that simplex to the starts.
These extended arcs are disjoint except at their common origin. No
path runs through another start or through the open face. Under an
orientation-preserving homeomorphism to a planar disk they give a
tripod. The two arms to the first two endpoints form a crosscut.
The side incident to the positive sector from the first spoke to
the second meets the positive boundary arc from the first endpoint
to the second, by the Jordan curve theorem applied to the crosscut
closed by that boundary arc (the disk is on the left along the arc).
The third arm starts in the other sector and cannot cross, proving
the order assertion. This also covers arms ending immediately at a
boundary vertex.

### Strict triangle areas

Let $D(q)_i=\sum_b H_{ib}p_b$ and fix the boundary as prescribed.
All interior images are interior by strict positivity and full dimension.
Let $M$ be the matrix on all vertices with interior rows
$e_i^T-\sum_jq_{ij}e_j^T$ and boundary rows $e_b^T$. Let $B_0$ have
three columns with boundary rows $(p_b^T,1)$ and interior rows zero.
Then $M$ is invertible by uniqueness, and $M^{-1}B_0$ has rows
$(D(q)_v^T,1)$. For the selector $S$ of rows $a,b,c$ in positive order,
block elimination gives
$$
\det\begin{pmatrix}M&-B_0\\ S&0\end{pmatrix}
=\det M\ \det(SM^{-1}B_0)
=\det M\ [D(q)_a,D(q)_b,D(q)_c].
$$
Expand the left side multilinearly in interior rows by choosing one
arrow $i\to j$ at every interior vertex, with weight $\prod_i q_{ij(i)}$,
using rows $e_i^T-e_j^T$. Do the same in $\det M$.
If the arrows contain a directed cycle, its rows sum to zero in
both expansions. Otherwise each vertex follows arrows to a boundary
root, and ordering by increasing distance to the root makes the chosen
$M$ unit triangular under simultaneous permutation. Its determinant is
one. In particular $\det M>0$ since a choice decreasing graph distance
to the boundary exists.

For each acyclic choice, the same block elimination now gives the signed
area determinant of the three root positions, since extension along an
arrow copies its destination value. Repeated roots give zero. Distinct
roots give disjoint paths, hence cyclically ordered roots, so the
determinant is nonnegative by convexity, allowing marks. The three paths
just constructed extend to an acyclic choice by pointing all remaining
interior vertices toward decreasing distance from their union and the
boundary taken together. This term has positive weight and strictly
positive determinant. This proves strict positivity for every face.

### Why the triangles give a homeomorphism

For any simplexwise affine map as above with positive face determinants,
interior vertices in the interior, and the prescribed boundary, a point
of $\operatorname{int}P$ off the finitely many image edges lies in exactly
one image triangle. Indeed sum the oriented turns about that point
along all triangle boundaries. Internal edges cancel while the outer
boundary gives $2\pi$, since it traverses the convex polygon once,
including its marks. Each positive triangle contributes $2\pi$ if it
contains the point and zero otherwise (in the latter case its directions
lie in an open semicircle by strict separation). Thus the image covers
a dense subset and by compactness all of $P$.

At each interior preimage every sufficiently small neighbourhood maps
over a neighbourhood of its image. This is immediate inside a triangle,
and at an open interior edge the two positive triangles lie on opposite
sides. At an interior vertex successive link rays turn positively by
angles in $(0,\pi)$, with total a positive multiple of $2\pi$ as the
cycle closes. Their sectors therefore cover all directions, and finitely
many sufficiently small incident subtriangles cover a disk around the
image. Two different interior preimages would now give two preimages
off the image edges by taking disjoint neighbourhoods, a contradiction.
Every interior point maps into the interior because each interior edge
and triangle contains an interior vertex with positive barycentric
coefficient on its relative interior. The boundary map is a homeomorphism
by the prescribed order. Compactness gives the asserted homeomorphism.

This proves exactly the embedding assertion for a disk without dividing
edges, with positive weights on every neighbour and a homeomorphic
convex polygon boundary. If a planar source triangulation is desired,
first use the same argument with a regular $m$-gon and uniform walk.
This realizes the abstract disk by straight triangles. On this source
the desired map is affine on each triangle, has the given strictly
positive convex combinations at interior vertices, and sends successive
boundary edges bijectively to the consecutive subsegments of $\partial P$.
Thus the planar convex-combination hypotheses hold even with marks.
No separate embedding result is required.

### A continuous choice of walk

For a drawing $x$ and interior vertex $i$ write $d_j=x_j-x_i$ for its
neighbours in link order. The cones on successive pairs of rays form
a complete fan with disjoint interiors since the embedded star covers
a neighbourhood once. For each $j$ express $-d_j$ as a nonnegative
combination $\sum_h c_{jh}d_h$ using a containing cone and zero elsewhere.
The two generators are independent. On a shared ray either cone gives
the same coefficients, supported on that ray alone. The assigned
coefficients depend continuously on $x$ by solving the two-by-two
systems and pasting on the finitely many relatively closed regions
where each choice has nonnegative coefficients.
Set $w_h=1+\sum_j c_{jh}$ and $q_{ih}(x)=w_h/\sum_t w_t$.
Then $\sum_h w_hd_h=0$, giving a continuous positive walk and
$D(q(x))=x$. The uniform walk supplies a drawing. Convexity of the walk
space now gives a continuous interpolation
$$K(x,y,t)=D((1-t)q(x)+tq(y))$$
with endpoints $x,y$ and $K(x,x,t)=x$. In particular $GT(P,T)$ is
contractible and connected.

## 2. The face condition

The corners maximizing a functional form the vertex set of its
maximal face. Intersecting finitely many such faces, when the intersection
is nonempty, gives the maximizing face for the sum, since equality
in the sum of the upper bounds requires equality in every term.
In particular a common point implies a common corner.

At a corner $p$, the normal cone $C_p=\{u:p\in F_P(u)\}$ is the
closed positive span of its two adjacent outward normals. Indeed the
inequalities comparing $p$ with the two adjacent corners cut out this
cone, and its generators support all of $P$ there. Its interior consists
of vectors exposing $p$ alone, by strictness against both neighbours.
The intersection of the cones of two endpoints of a side is precisely
the outward normal ray including zero. If the side normals lie on only
two lines through zero then $P$ is a parallelogram. In fact all four
rays must occur, since otherwise there would be a nonzero direction
having nonpositive product with every outward normal and the defining
half-planes would contain a ray from any point of $P$. Each outward
ray supports only one maximal side.

Suppose (c) holds. In rank zero we have (i), and in rank one applying
(c) to a generator and its negative gives (ii). Assume $r\ge2$, and
write $D_l:U\to\mathbb R^2$ for coordinate projection.

**A surjective projection.** If $D_j$ is onto and $w\in\ker D_j$,
choose $u$ with $u_j$ exposing a single corner $p$. For every real $t$,
(c) gives $\langle u_l+tw_l,p-z\rangle\ge0$ for every $z\in P$ and
every $l$. The coefficient of $t$ must vanish, forcing $w_l=0$ by
full dimension. Hence $r=2$ and $U$ consists of tuples $(A_l v)_l$
where $A_l=D_lD_j^{-1}$ and $A_j=1$. On the interior of each $C_p$,
(c) gives $A_lv\in C_p$, hence $A_l C_p\subset C_p$ by closure.
Thus every side normal is an eigenvector with nonnegative eigenvalue,
by intersection of adjacent cones. Three distinct normal lines force
$A_l$ to be scalar, since the third eigenvector has both coefficients
nonzero in a basis from the first two. Dividing the nonnegative scalars
by their sum (positive since $A_j=1$) and rescaling the parameter gives
(iii). With only two lines the polygon is a parallelogram, with normal
lines generated by $\xi,\eta$ from the square coordinates. Normalize
the two lists of eigenvalues separately, rescaling the two parameters,
to obtain (iv).

**All projections have rank at most one.** Write each nonzero projection
as $D_lu=\ell_l(u)w_l$ with $w_l\ne0$. The forms $\ell_l$ have zero
common kernel and thus span $U^*$. Pick independent $\ell_i,\ell_j$.
Both signs of each can be prescribed independently. Hence each face
$F_P(\pm w_i)$ meets both $F_P(\pm w_j)$ and conversely. Opposite
faces of a nonzero functional are disjoint because $P$ has interior.
Consequently all four are sides, and the two directions are nonparallel
(otherwise two of the required intersections would be empty).
Each side is adjacent to both sides of the other pair, so these four
sides already form the entire boundary cycle. This gives a parallelogram.
Choose square coordinates with $X=1,Y=1$ on the positive $i,j$ sides
respectively, absorbing positive constants into the forms so that
$D_i=\ell_i\xi$, $D_j=\ell_j\eta$.

Write $D_l=\phi_l\xi+\psi_l\eta$ for all $l$. If $\ell_i(u)>0$ the
common point has $X=1$ and therefore $\phi_l(u)\ge0$, by independent
maximization over the square. For $\ell_i(u)<0$ the reverse holds.
Approaching its kernel from both sides gives $\phi_l=0$ there, so
$\phi_l=a'_l\ell_i$ for $a'_l\ge0$. Equally $\psi_l=b'_l\ell_j$
with $b'_l\ge0$. Thus $(\ell_i,\ell_j)$ is injective, and it is onto
by independence. We get $r=2$ and (iv) after normalizing as above.

Conversely, zeros contribute the entire polygon, and checking the two
signs suffices for (ii). In (iii) all nonzero entries expose the same
face. In (iv) choose the square corner maximizing $sX+tY$, choosing
either endpoint when a coefficient vanishes. Since the two weight
lists are nonnegative it maximizes each $s a_l X+t b_l Y$.
This includes all cases and proves (c) equivalent to (d).

## 3. Changing the data without changing the boundary

Let $q$ be any positive walk with $x=D(q)$, and $H=H(q)$. For boundary
factors $t_b>0$ define
$$h_i^t=\sum_b H_{ib}t_b,\qquad q^t_{ij}=q_{ij}h_j^t/h_i^t.$$
Here $h_b^t=t_b$. Harmonicity of $h^t$ makes $q^t$ a positive walk.
For any harmonic $f$, division by $h^t$ gives a $q^t$-harmonic function
since $\sum_j q^t_{ij}f_j/h_j^t=f_i/h_i^t$. Taking $f_i=H_{ib}t_b$
for each fixed $b$ proves, by uniqueness,
$$H(q^t)_{ib}=H_{ib}t_b/h_i^t,\qquad
 D(q^t)_i=\frac{\sum_b H_{ib}t_b p_b}{\sum_b H_{ib}t_b}.$$
This operation is continuous in the walk and factors, is the identity
for unit factors and preserves the boundary. In particular when
$t_b=1+d_b$ the new interior position is
$$\frac{x_i+\sum_b H_{ib}d_b p_b}{1+\sum_b H_{ib}d_b}.\tag{1}$$
Start each retargeting from the continuous choice $q(x)$ in Section 1.
Within a multistep construction we may carry the transformed walk
forward along with its drawing.

We will invert continuous families of strictly monotone functions of
one variable on intervals. On the set of attainable parameter and
value pairs the unique inverse is jointly continuous. Indeed at any
inverse value, take points arbitrarily close on each available side.
The strict comparisons of their images with the target persist nearby
in parameter and target, trapping the inverse. At an included endpoint
the domain itself gives the missing bound.

### Scalar row

For the generator $u$ in (ii), put $l_*=-\sum_l h(-u_l)$,
$h_*=\sum_l h(u_l)$. The range on $(\operatorname{int}P)^k$ is
$(l_*,h_*)$ by convexity, strictness for a nonzero entry and
approximation of extrema. Pick a common maximizing corner $p_+$ and a
common minimizing corner $p_-$. To increase $f_u$ evaluated at the
distinguished positions, use $d\ge0$ at $p_+$ alone in (1). The $l$th
position moves a fraction $dH_{v_l,+}/(1+dH_{v_l,+})$ toward $p_+$.
This increases from zero to limit one, so every nonzero summand
strictly increases to its supremum. The total reaches every intervening
target uniquely. For a decrease use $p_-$, giving strict decrease to
limit $l_*$. The inverses are continuous by the preceding argument
and both give $d=0$ for the current value. Pasting on the two closed
regions cut out by the weak comparisons gives a continuous retargeting
equal to $x$ at the current value.

### Weighted centre

For (iii) let $\mu(x)=\sum_l m_l x_{v_l}$, with range on unrestricted
interior tuples exactly $\operatorname{int}P$ by convexity and equal
tuples. For target $p$ there use $t_b=\exp\langle w,p_b\rangle$ and
minimize over $w\in\mathbb R^2$
$$G(w)=\sum_l m_l\log Z_{v_l}(w)-\langle w,p\rangle,\qquad
 Z_i(w)=\sum_b H_{ib}\exp\langle w,p_b\rangle.$$
The gradient of $\log Z_i$ is the transformed position. Differentiating
again in a direction $v$ gives the mean square of $\langle v,p_b\rangle$
minus its squared mean under weights $H_{ib}t_b/Z_i$. This is positive
for $v\ne0$ since every weight is positive and the boundary spans
affinely. Thus $G$ is strictly convex. With $\rho=\operatorname{dist}
(p,\partial P)>0$ we have
$$G(w)\ge\sum_l m_l\log\min_b H_{v_l b}+h(w)-\langle w,p\rangle
\ge\sum_l m_l\log\min_b H_{v_l b}+\rho |w|,$$
using the disk about $p$ of radius $\rho$. Thus there is a unique
minimizer. Since $G(0)=0$, this bound keeps minimizers locally bounded
as $x,p$ vary. Every subsequential limit for convergent inputs has
zero gradient at the limiting inputs by continuity, hence is their
unique minimizer. This proves continuity. The gradient equation gives
the target centre and for the current centre it holds at zero, so the
drawing is unchanged.

### Independent coordinates of a parallelogram

Use $A=\sum_l a_l X(x_{v_l})$, $B_y=\sum_l b_l Y(x_{v_l})$. On
unrestricted interior tuples their joint range is $(0,1)^2$ by taking
equal entries. Write $X_l,Y_l$ for the current coordinates. To increase
$A$ while keeping $B_y$, boost only the corners $(1,0),(1,1)$ by
increments $d_0,d_1\ge0$. Write $\gamma_l,\delta_l$ for their strictly
positive absorption probabilities at $v_l$ and
$D_l=1+\gamma_l d_0+\delta_l d_1$. Since affine coordinates respect (1),
the new weighted values are
$$A'=1-\sum_l a_l(1-X_l)/D_l,\qquad
 B'_y=\sum_l b_l(Y_l+\delta_l d_1)/D_l.$$
The first strictly increases in either increment. The derivatives
of the second with respect to $d_0,d_1$ are respectively
$$-\sum_l b_l\gamma_l(Y_l+\delta_l d_1)/D_l^2<0,\qquad
 \sum_l b_l\delta_l(1-Y_l+\gamma_l d_0)/D_l^2>0.$$
Strictness needs only some positive weight in each list.

Fix a total $d>0$. At $((1-\kappa)d,\kappa d)$ the second value
increases strictly from below $B_y$ to above it as $\kappa$ runs from
zero to one. Thus its balanced ratio is unique and continuous in the
walk and $d>0$. For $d=0$ set both increments to zero. They are
continuous there since both lie in $[0,d]$, irrespective of the ratio.
As $d$ increases both balanced increments increase strictly. Otherwise
one would weakly decrease while the other strictly increased, changing
$B'_y$ strictly. Therefore the balanced $A'$ increases strictly from
$A$ and tends to one by
$$0<1-A'\le\sum_l a_l(1-X_l)/(1+d\min(\gamma_l,\delta_l)).$$
The inverse in $d$ exists for every $A\le\alpha<1$, is continuous
also at $\alpha=A$, and gives zero there. The balanced increments
are thus unique for this target on this side. Equivalently one may fix
$d_0>0$ and solve uniquely for $d_1$, since $B'_y$ starts below $B_y$
and tends to one. This describes the same curve.

Apply the construction to $1-X,Y$ to decrease $A$. The resulting
walks paste continuously on the two relatively closed target regions,
agreeing with the starting walk on equality. From this new walk and
its drawing exchange $(X,a)$ with $(Y,b)$, using reflection again if
needed, to set $B_y=\beta$ while preserving $A=\alpha$. This is
continuous in the starting drawing and both targets, reaches every
$(\alpha,\beta)\in(0,1)^2$, and leaves the original drawing unchanged
when both targets are current. Marks require no change to the factors
at the four corners or to the argument.

### Passing to the given output space

In (i) set $R(x,0)=x$. In each other case let $\Psi$ on tuples be the
scalar, centre or coordinate pair just treated. Its linear part has
independent rows forming a basis of $U$ by (d). Thus
$L=M(\Psi-\Psi(0))$ for an injective linear map $M$ from the reduced
output space into $\mathbb R^s$ (its rank is $r$). For $z\in B$ use
the reduced target $M^{-1}z+\Psi(0)$, with inverse on the image.
It belongs to the stated range by definition of $B$. The constructions
therefore give a continuous $R$ with
$$E(R(x,z))=z,\qquad R(x,E(x))=x.$$

## 4. Topological consequences

Fix a drawing $x_*$ and set $\sigma(z)=R(x_*,z)$. This is a continuous
section, proving surjectivity. For any space $Y$, homotopy
$F:Y\times[0,1]\to B$ and continuous initial lift $g$ of $F(-,0)$,
the map $(y,t)\mapsto R(g(y),F(y,t))$ is the required lift by the
two identities. This gives a Hurewicz fibration. Set
$$\mathcal H(x,t)=R(K(x,\sigma(E(x)),t),E(x)).$$
The identities give endpoints $x,\sigma(E(x))$ and constant $E$-value.
If $x=\sigma(z)$ then $K$ interpolates from $x$ to itself and is
constant, so $\mathcal H$ fixes the section pointwise. Restriction
gives the same strong deformation retraction over every subset $S$,
since $\sigma(B)\cap E^{-1}(S)=\sigma(S)$. The section there is a
homeomorphism onto its image with inverse $E$. For convex $C$,
$C\cap B$ is convex by linearity and convexity of the interior product.
If nonempty, after the retraction contract its section image by
transporting straight segments to a fixed point through $\sigma$.
This proves (a). Taking singletons yields (b).

## 5. Failure of the face condition fixes a direction and an open set

Suppose (c) fails. We may choose $u\in U$ with **two disjoint**
maximizing faces. Indeed start with a tuple with empty intersection.
Ignore entire-polygon faces. If the remaining faces meet pairwise,
none can be a singleton since it would be common to all. There must
then be at least three distinct pairwise meeting sides. In the cycle
of maximal sides each is adjacent to just two others, so this happens
only for the three sides of a triangle. Negating the tuple replaces
these by the three different opposite corners, and $-u\in U$.

Fix indices $i,j$ of disjoint faces for the chosen sign and
$f_u=\lambda L$. Define
$$\Delta(z)=\sum_l(h(u_l)-\langle u_l,z_l\rangle)
=\sum_l h(u_l)-\lambda L(z).$$
For some $\epsilon>0$ the two closed caps in $P$ defined by the
individual deficits at $i,j$ being at most $\epsilon$ are disjoint.
Otherwise compactness as $\epsilon\downarrow0$ would give a common
maximizer. If $p,q$ are closest points of the respective caps, let
$\nu=(p-q)/|p-q|$. Differentiating squared distance along segments
from $p$ in its cap, and from $q$ in the other, shows that projection
on $\nu$ is at least $\langle\nu,p\rangle$ on the first and at most
$\langle\nu,q\rangle$ on the second. Since all deficits are nonnegative
on $P^k$, $\Delta(z)<\epsilon$ forces $\langle\nu,z_i-z_j\rangle>0$.

Choose $y^0\in(\operatorname{int}P)^k$ with $\Delta(y^0)<\epsilon$,
all entries distinct and no other entry on the line through entries
$i,j$. The strict inequality holds on a nonempty open set by interior
approximation of individual maximizers. The exceptions to generic
position are zeros of finitely many nonzero polynomials, whose product
cannot vanish on an open box by successive univariate restriction.

Let $o=(y_i^0+y_j^0)/2$, $e=(y_i^0-y_j^0)/2$ and let $e^\perp$ be
$e$ turned counterclockwise by $\pi/2$. In the frame $o+se+te^\perp$ set
$$Q(\rho)=\{|s|\le\rho(1+\gamma),\ |t|\le\rho\gamma\}.$$
Choose $\gamma>0$ small so $Q(1)$ is inside $\operatorname{int}P$
and misses every other entry. This follows by positive distance of
the limiting closed segment to the excluded compact sets. Fix
$1/(1+\gamma)<\rho_*<1$. Both entries $i,j$ are strictly inside
$Q(\rho_*)$. Choose pairwise disjoint closed nondegenerate triangles
$T_l^*$ about the respective $y_l^0$ as interior points, all in
$\operatorname{int}P$, those for $i,j$ inside $\operatorname{int}Q(\rho_*)$
and the others outside $Q(1)$. They can be chosen small enough that
$\Delta<\epsilon$ throughout their product by continuity. Put
$$O=\prod_l\operatorname{int}T_l^*,\qquad W=L(O).$$
This is nonempty and relatively open in $\operatorname{im}L$ since
a linear right inverse on that image lifts small changes to small
changes. All choices depend only on $P,L$. For any admissible pair
and any drawing with $E(x)\in W$, its distinguished tuple has the
same deficit as some $y\in O$ and so lies in the required half-plane
condition. The drawing need not have its distinguished entries in
the chosen triangles.

## 6. The winding function for an arbitrary disk

Injectivity keeps $x_{v_j}$ off each guide segment, so its two endpoint
vectors are nonzero and never opposite. The principal signed turn is
continuous and is the argument change along the segment, since the
segment of vectors lies in an open half-plane through the origin.
At the boundary, the supporting normal has strictly positive product
with $p_b-x_{v_j}$ even when $b$ is a mark. Thus the specified branch
$\beta_b(x)$ is continuous on the whole drawing space. Likewise
$\alpha(x)$ is continuous on $\mathcal G$. Starting at $\beta_{g_0}(x)$
and adding $\tau_g(x)$ gives an argument of $x_{v_i}-x_{v_j}$.
Subtracting $\alpha(x)$ therefore gives an integral multiple of
$2\pi$. This proves continuity and integrality of $J_g$.

For two guides the expression
$$(\tau_g+\beta_{g_0}-\tau_{g'}-\beta_{g'_0})/(2\pi)$$
is continuous and integer valued on the **whole** drawing space,
as both lifted arguments end at the same direction. By Section 1 it
is constant, so the difference on $\mathcal G$ is constant even if
$\mathcal G$ is disconnected.

Deleting $v_j$ preserves graph connectivity by the link detour.
A shortest path from $v_i$ to the boundary in this graph reverses
to a guide with $M\le n-1$ edges, since after its start it visits
distinct interior vertices other than $v_j$. For any guide the turn
sum lies in $(-M\pi,M\pi)$, and each endpoint branch has range in an
open interval of length $\pi$. Thus $J_g$ lies in the open interval of
length $M+1$ centered at $(\beta_{g_0}-\alpha_0)/(2\pi)$, where the
unadorned $\beta_{g_0}$ denotes the fixed normal angle. Such an interval
contains at most $M+1$ integers. Apply this to the shortest guide and
use the constant difference to obtain at most $n$ values for every guide.

## 7. Completing prescribed triangles

We need the following elementary planar fact. Given a finite set $V$
in $P$ with the specified boundary points as exactly its boundary
members, one can triangulate $P$ on $V$ containing any prescribed
segments between members with no further member on a segment and
with intersections only at common ends. Any triangle whose sides are
prescribed and whose only members of $V$ in the closed triangle are
its corners is then a face.

Include consecutive boundary segments. They cannot cross a prescribed
segment by convexity, and overlaps other than equality are excluded
by the no-further-member rule. Extend the set of segments maximally
under the same rules, possible by finiteness. Call the union with $V$
the graph $G$. Rotate axes so distinct vertices have distinct horizontal
coordinates.

For a component $f$ of $P\setminus G$ take a leftmost point of its
closure. It belongs to $G$ since $f$ is open and its frontier lies
in $G$. It cannot lie inside a graph edge, since locally $f$ would
contain an open half-disk along a nonvertical diameter, reaching farther
left. So it is a vertex $v$. In a sufficiently small disk about $v$,
some open sector of the complement belongs to $f$. It is contained
in the right half-plane and no incident edge is vertical, so has
angle strictly less than $\pi$ and is bounded by two consecutive edges
$vu,vw$. This also excludes an isolated vertex or a single incident
radius. Put $T_0=\operatorname{conv}(v,u,w)$.

If $T_0$ contains another vertex, choose one $z$ of greatest distance
from the line $uw$, allowing distance zero. It is off the two edges
from $v$. Cut $T_0$ by the parallel through $z$ and retain the triangle
at $v$, possibly all of $T_0$. Its only vertices of $V$ are $v$ and
points on its base. Thus $vz$ is admissible and lies strictly between
the incident rays. No graph segment can enter the open cut-off
triangle. Indeed none from $v$ enters the sector, and any other such
segment would intersect the closed cut-off triangle in a chord whose
two ends must both be on its base. An end inside the triangle would
be a vertex, and contact with either bounding edge is possible only
at a shared endpoint, which apart from $v$ can only be on the base.
This contradicts entry into the interior. Hence $vz$ could be added,
contrary to maximality.

With no further vertex in $T_0$, the same chord argument using base
$uw$ excludes entry into its interior. The base is admissible and
must be present, since transverse crossing would enter the triangle
and collinear overlap forces equality. The open triangle meets $f$,
is connected and has boundary in $G$, so equals $f$. This proves
that every component is triangular. There are finitely many, and
their closures cover $P$ by density. Their interiors are disjoint
and their sides are graph segments, so intersections are common
faces by the segment rules. Every vertex is used since none can be
in an open triangle or inside an edge, and every graph segment is
used by considering an interior point of it. Finally an empty
prescribed triangle cannot have an edge entering it, since such an
edge would have to cross a side or join two corners. It is therefore
a face, proving the fact.

## 8. A disk admitting many twists

Let $N\ge1$. Write $q_d$ for the four corner vectors of $Q(1)$ from
$o$ in counterclockwise order, starting with $(1+\gamma)e+\gamma e^\perp$,
with $d$ modulo four. Use the $4N+1$ rings
$$\rho_h=1-(1-\rho_*)h/(4N),\qquad
 z_{h,d}=o+\rho_h q_d,\qquad 0\le h\le4N.$$
In layer $h$ between rings $h-1,h$ write $O_d=z_{h-1,d}$ and
$I_d=z_{h,d}$. The four sectors from $o$ decompose it into convex
trapezoids $O_dO_{d+1}I_{d+1}I_d$. Indeed in the basis
$q_d,q_{d+1}$ their translated coordinates satisfy $s,t\ge0$ and
$\rho_h\le s+t\le\rho_{h-1}$. Prescribe in each trapezoid the triangles
$$ (O_d,O_{d+1},I_{d+1}),\qquad(O_d,I_{d+1},I_d). \tag{2}$$
The other diagonal would instead give
$$ (O_d,O_{d+1},I_d),\qquad(O_{d+1},I_{d+1},I_d). \tag{3}$$
Both ordered pairs of triangles tile the trapezoid positively.
Their respective doubled areas are $\rho_{h-1}$ and $\rho_h$ times
$(\rho_{h-1}-\rho_h)\det(q_d,q_{d+1})>0$, directly by subtraction.

Use all boundary points, ring points, and for each $l$ the three
corners of $T_l^*$ and its point $y_l^0$, now called vertex $v_l$.
Prescribe all sides in (2) and the three fan triangles from $v_l$
to the sides of $T_l^*$. These prescriptions satisfy Section 7
since consecutive layers share only their common ring with matching
edges, and the small triangles are disjoint and miss the layers.
All prescribed triangles are empty of other vertices. Complete to a
triangulation. Split each dividing edge at its midpoint and join the
midpoint to the opposite vertices of its two incident triangles.
The midpoint is interior, since a segment in a supporting side joining
nonconsecutive boundary points would contain another vertex.
Each split removes exactly one dividing edge, creates none, and
leaves the prescribed faces intact since they have no boundary vertex.
There were at most $\binom m2-m$ such edges. The resulting $T_N$
has prescribed boundary, no dividing edge, and
$$ k\le n\le 4(4N+1)+4k+m(m-3)/2=16N+D.$$

For $0\le a<N$ and any $y\in O$ send
$$ z_{h,d}\longmapsto z_{h,d-\min(h,4a)},\qquad v_l\longmapsto y_l,$$
fixing all remaining vertices. Call the positions $x^{a,y}$.
The first and last rings are fixed. In a layer $h\le4a$ put $s=h-1$.
The outer labels shift by $-s$ and the inner labels by $-s-1$.
Hence (2) goes to the first triangle of (3) at index $d-s$ and
the second at index $d-s-1$, in the displayed orientations.
This is why the shift is clockwise. Later layers are fixed since
$4a$ is a multiple of four. Each small fan is again a positive
subdivision because its apex stays strictly inside. No other triangle
moves, since every intermediate ring vertex and every fan apex has
a neighbourhood covered by prescribed faces. Thus all faces retain
positive orientation, and Section 1 gives a drawing with exactly the
distinguished positions $y$.

### The signed change

Use a guide from the boundary to $z_{0,0}$ outside the open outer
rectangle, then through $z_{h,0}$ for $h=1,\ldots,4N$, then to $v_i$
inside $Q(\rho_*)$ avoiding $\operatorname{int}T_j^*$. Such end paths
exist in the graph. Each of the two indicated closed regions is
connected (a segment across a removed interior can be detoured along
its boundary) and is a union of closed faces because its contours are
edges. Its graph is connected, since different graph components would
partition these finitely many triangles into disjoint closed unions.
The middle edges are present in (2).

Fix $y$. Compare with $a=0$. The end paths, branch angles and both
distinguished points agree, so the change in $J_g$ is the winding
about $y_j$ of the new middle path followed by the reverse old one.
Both paths stay in the closed layers by (2) and (3). This closed
curve has constant winding throughout $\operatorname{int}Q(\rho_*)$,
since the sum of its segment turns divided by $2\pi$ is continuous
and integer valued there. We can compute at $o$. The old path is
radial. For $1\le h\le4a$ the new path turns from direction
$q_{1-h}$ to $q_{-h}$, hence through the negative of the positive
angle from $q_{-h}$ to $q_{1-h}$. Each positive angle is less than
$\pi$, and four successive ones sum to $2\pi$ since the four rays
surround $o$. Later edges are radial. Therefore
$$J_g(x^{a,y})=J_g(x^{0,y})-a.$$
By Section 6 this difference holds for every guide.

For **each** $c\in W$ take any $y\in O$ with $L(y)=c$. These $N$
drawings for the same $T_N,v,y$ are in its fibre, and the entire fibre
lies in $\mathcal G$ by Section 5. Its connected subsets have constant
$J_g$, so it has at least $N$ connected components. The choice of
$W$ precedes $N$ and the choice of $T_N,v$ precedes $c$.
Taking $N=2$ contradicts (b) whenever (c) fails. Together with
Sections 2–4 this proves all equivalences and the additional assertions
for a fixed polygon.

## 9. Varying the polygon

Suppose (c) holds for every polygon. In any tuple $u\in U$ two nonzero
entries cannot be negative multiples, since opposite faces are disjoint.
If $u_i,u_j$ are independent, take the inverse image of the triangle
$s,t\ge0,\ s+t\le1$ under the linear isomorphism
$p\mapsto(\langle u_i,p\rangle,\langle u_j,p\rangle)$. Their two
maximal faces are distinct singletons, again impossible. Thus within
each nonzero tuple all nonzero entries are positive multiples of one
another. The sum map $w(u)=\sum_l u_l$ is consequently injective on
$U$ and $u_l=m_l(u)w(u)$ with uniquely normalized nonnegative weights.
Nonzero proportional tuples have identical weights. For independent
$u,u'$ the two sums are independent by injectivity, and comparing
coefficients in
$$m_l(u)w(u)+m_l(u')w(u')=m_l(u+u')(w(u)+w(u'))$$
gives identical weights again. If $U=0$ choose any normalized weights.
Every row thus factors through the same $\mu$, giving $L=A\circ\mu$
by using the row sums as rows of $A$. Conversely this factorization
makes every tuple in $U$ of the form $(m_l w)_l$, giving (c) for
every polygon.

Finally take $k=2$, $a=(1,0)$, $b=(0,1)$ in the parallelogram
construction for the given distinct vertices. The output
$(X(x_v),Y(x_w))$ is the reduced affine coordinate pair itself.
Section 3 supplies both identities over $(0,1)^2$ and Section 4 gives
the fibration and contractible fibres, including when there are marks.

All arguments above are independent of finite computation.
