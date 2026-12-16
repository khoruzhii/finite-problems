# The bilinear rank of ternary field multiplication in degrees six and seven

**Theorem.** Over $F=\mathbb F_3$, the unrestricted bilinear ranks of multiplication satisfy $\mu_3(6)\ge15$ and $\mu_3(7)\ge18$. Both bounds are attained.

The proof restricts the first input to a two-dimensional space on which few terms survive. A minimum-weight slice gives a basis of the field, and a second slice constrains the remaining terms on the restriction. Short words outside the restriction then constrain extensions to a formula for the whole field.

## 1. Slices and evaluation codes

Write $K=\mathbb F_{3^n}$ and $M_x(y)=xy$. Suppose there is a formula of length $r\le14$ for $n=6$ or $r\le17$ for $n=7$. Write it as
\[
xy=\sum_{i=1}^{r} a_i(x)b_i(y)c_i,
\]
where $a_i,b_i\in K^\vee$ are $F$-linear forms chosen independently and $c_i\in K$. The rank $\mu_3(n)$ is the least length of such a formula. Choose a shortest formula and write $M_x=\sum_i a_i(x)R_i$, with $R_i=c_i b_i$. Each $a_i$ and $R_i$ is nonzero. The $R_i$ are independent, since a dependence lets us substitute for one of them and eliminate its term. To pad to a prescribed length $r$, extend the independent list by rank-one matrices with $a_i=0$. The elementary matrices span $\operatorname{End}_F(K)$, so this extension is possible.

Use the linear evaluation code
\[
C=\{(a_i(x))_{i=1}^r:x\in K\}\subset F^r.
\]
The weight of a word is its number of nonzero coordinates. For $x\ne0$, $M_x$ has rank $n$, hence the corresponding word has weight at least $n$. In particular the evaluation map is injective and $\dim C=n$. The minimum distance of $C$ is its least nonzero weight.

The support of a word is its set of nonzero coordinates. The support of a subcode is the union of its word supports. We call a one-dimensional space a projective point and count weights on projective words, one per nonzero word up to sign. On a $k$-dimensional subcode each coordinate in its support contributes to $3^{k-1}$ of the projective weights, since the nonzero evaluations of a nonzero linear form occur on $2\cdot3^{k-1}$ vectors. Thus the sum of those weights is $3^{k-1}$ times the support size.

**Puncturing at a minimum word.** Let $w$ have minimum weight $d$ in $C$. Deleting its support gives a residual code of dimension $\dim C-1$. The kernel contains $w$. An independent word in the kernel could be combined with $w$ to cancel one more coordinate, giving a nonzero word of weight less than $d$. Over each residual word the three lifts differ by multiples of $w$, and their total weight on the deleted positions is $2d$. If the residual word is nonzero, at least one lift has weight at most $\lfloor2d/3\rfloor$ there, so the residual distance is at least $\lceil d/3\rceil$. A lift of a residual word of weight $h>0$ spans with $w$ a two-dimensional subcode of support $d+h$.

We also use the following description of the lifts. After scaling the deleted coordinates to make $w$ equal to $1$ there, choose a linear section of the residual code. In coordinates $m$ on the residual message space, the deleted entries of a lift are
\[
p_i\cdot m+\tau,\qquad \tau\in F.
\]
The $p_i$ are vectors in the dual message space. Adding a common vector to the $p_i$ changes the section and leaves the code unchanged. The searches can therefore anchor one $p_i$ at zero and arrange the remaining ones in order, allowing repetitions. For a residual word of weight $h(m)$ the necessary condition for minimum distance at least $d$ is
\[
\#\{i:p_i\cdot m=v\}\le h(m)\qquad(m\ne0,\ v\in F).
\tag{1}
\]
This follows by taking $\tau=-v$. The condition covers all lifts over nonzero residual words. Counts for a partially chosen list can only increase as the list is extended.

A parity check is a full-row-rank matrix whose kernel is the code. A word of weight $h$ gives a dependence on its $h$ support columns with all coefficients nonzero. Thus distance at least three requires nonzero, pairwise nonproportional columns. Distance at least four also excludes collinear triples of column points. Changing the check basis leaves the code unchanged. Permuting and scaling columns preserves weights and support sizes, and these changes on residual coordinates extend to the original code.

## 2. Finding the two-dimensional restriction

We use the term *pencil* for the multiplication slices parametrized by a two-dimensional subspace of the first input. Its support is the support of the corresponding two-dimensional subcode.

### Degree six

At length $14$ the minimum weight is $6$. If it were $d\ge8$, the residual code would have dimension five, distance at least three, and length $14-d\le6$. Deleting two more coordinates would still leave an injective code, which needs at least five coordinates. If $d=7$, the residual code has length seven, dimension five, and distance at least three. Its two-row parity check would require seven nonzero columns pairwise nonproportional, with only four projective points available. Both cases are impossible.

We will first exclude support-eight pencils at length $14$, allowing independent padding. This also handles shorter formulas. To see the implication, pad a shorter formula first to length $13$. At that length $d\ge7$ already gives residual length at most six and distance at least three, so $d=6$. The residual code has length seven, dimension five, and distance at least two. The same parity-check argument gives a word of weight two and hence a support-eight pencil. Adding one more independent term with zero first coefficient preserves this pencil. Consequently, after the support-eight exclusion we can suppose a length-$14$ formula is shortest and all its coordinates are used.

**Two minimum words.** Suppose a ternary code of length $14$, dimension six and distance six has no two-dimensional subcode of support eight. Then it has two weight-six words whose supports have union of size nine. The finite check is `two_minimum_words::check()` in the degree-six `main`.

Puncture at any weight-six word $w$. The residual code has length eight and dimension five. With no support-eight pencil its distance is at least three. Its parity-check columns give eight distinct projective points in $F^3$. The routine `parity_reps` lists the eight-point subsets modulo invertible changes of check coordinates, using the permutations from all invertible $3\times3$ matrices over $F$. There are three orbits. For each representative, `residual_zero_masks` solves the pivot coordinates of the parity equations from the five free coordinates and records the zero positions of each residual word.

If some weight-three residual word has an evaluation fiber of size three on the six deleted coordinates, one lift has weight six and spans the desired pencil with $w$. By (1), every fiber has size at most three. In the remaining case all three fibers have size two, and the lift search imposes this by reducing the bound in (1) to two for weight-three words. For two independent residual messages $m,m'$, let $j$ be the number of common zero positions outside the support of $w$. A fiber of the pair $(p_i\cdot m,p_i\cdot m')$ has size at most $5-j$. Otherwise two independent lifts vanish together in at least six coordinates, giving a pencil of support at most eight. Every pencil has support at least eight, since its four projective words have weight at least six and total weight three times the support size.

In `Extension`, the single-message tests use one representative of each projective point. The joint tests use the two least projective points of each two-dimensional message space as a basis. Changing the basis permutes the fibers. Fiber bounds of one give pairwise constraints, and the other bounds are tested incrementally. For every surviving list, `has_pair` reconstructs all weight-six supports. It takes the support of $w$ and the supports from each nonzero projective residual message and each choice of $\tau$. Every surviving list has a pair with union of size nine. The pair may omit $w$.

### Degree seven

Pad to length $17$ with independent matrices. We will find a pencil of support ten.

**Distance seven.** A code of length $17$, dimension seven and distance at least eight would give a length-$16$, dimension-six code of distance at least eight by imposing a zero coordinate, retaining six dimensions, and deleting that coordinate. If the distance of the resulting code is $d>8$, set $d-8$ coordinates in a minimum word's support to zero throughout the code. This preserves dimension and gives distance exactly eight, since weights decrease by at most $d-8$ and the selected word achieves equality. Puncturing at a minimum word now gives a length-$8$, dimension-five residual code of distance at least three.

In `exclude_distance_eight()` in the degree-seven `main`, the eight-column checks are enumerated up to invertible changes of check coordinates as above. The program solves for the three pivot coordinates to get $h(m)$, and `DistanceEightLift::extends` searches for eight deleted-coordinate forms satisfying (1). Negating $m$ permutes the fibers, and the bound for $h(m)=8$ is automatic. No list passes. Thus the original evaluation code has distance seven.

**Support ten.** The weight sum on a pencil is at least $4\cdot7$, so its support is at least ten. At support ten this sum is $30$, which forces a word of weight seven. Puncturing a minimum word of weight seven gives a length-$10$, dimension-six code of distance at least three. A residual word of weight three gives a support-ten pencil. If the residual distance is at least four, the parity-check columns are ten points in $F^4$ with no collinear triple.

The function `check_support_ten()` in the degree-seven `main` handles this second possibility. First `CapGeometry::check` verifies that all such ten-point sets are equivalent to the points of $z_0z_1+z_2^2+z_3^2=0$. Since the check has rank four, an independent set of four columns can be sent to the coordinate points. With these points fixed, the search adjoins points in order and removes the two other points on each projective line through a selected pair. To identify the resulting sets it lists the inverse images of the displayed quadric under each matrix whose columns form an ordered signed basis from that quadric. The first sign can be fixed because a common sign acts trivially on projective points. All 24 completed sets occur among these inverse images.

Use the resulting residual code and take $w$ as the first generator of the full code. In the generator matrix write the ten residual columns as $(0,h_j)$ and the seven columns on the support of $w$ as $(1,p_i)$. If there is no support-ten pencil, any seven columns have rank at least six. A set of rank at most five would have a kernel of dimension at least two in the message space, giving a pencil that vanishes on the selected coordinates. For a selection of $k$ columns of the second kind and $7-k$ of the first, with $k\ge3$, the rank condition requires the differences $p_i-p_{i_0}$ to span dimension at least $k-2$ modulo the selected $h_j$. Eliminating the first coordinate against $(1,p_{i_0})$ gives total rank $1+(7-k)$ plus the rank of the differences in the quotient. The class `OvoidLift` verifies independence of up to four residual generator columns, precomputes the quotient maps, and tries seven $p_i$ in sorted order with one anchored at zero. It rejects a partial list once a selection violates the condition. For $k=3$ this occurs precisely when both differences are in the span of some four residual columns. For $4\le k\le7$ it tests the ranks in the corresponding quotients. These necessary conditions suffice to exclude every list. The code at length $17$ therefore has a support-ten pencil.

## 3. Normal form for the pencil

In each case choose a word of weight $n$ on the pencil. If it comes from $x_0\in K^\times$, substitute $x_0x$ for $x$ and multiply the output by $x_0^{-1}$. The formula still gives multiplication, and the pencil is now $P=\langle 1,X\rangle$ with $X\notin F$. Scale the $n$ terms active at $1$ to have coefficient $1$ there, absorbing the scalars into their rank-one matrices. They sum to $I$. Put their output vectors in the columns of $G$ and their row factors in the rows of $B$. Then $GB=I$, so the rows of $B$ are the dual basis to the columns $g_1,\ldots,g_n$ of $G$. The terms are the diagonal projections in that basis. Scale the other pencil terms to have coefficient $1$ at $X$. In the chosen basis,
\[
M_X=D_X+A,\qquad D_Xg_i=\lambda_i g_i,\qquad Ag_i=(X-\lambda_i)g_i.
\tag{2}
\]
Here $A$ is the sum of the $s-n$ extra terms, where $s$ is the pencil's support size. For each $\lambda\in F$, its eigenspace for $D_X$ injects into $U=\operatorname{im}A$ by multiplication by $X-\lambda$.

- For $n=6$ and $s=8$, $\dim U\le2$, so the three eigenspaces each have dimension two and are exactly $(X-\lambda)^{-1}U$.
- For $n=6$ and $s=9$, use the second minimum word as $X$. The three extra terms are active at $X$, leaving exactly three active terms among the original six. The zero eigenspace of $D_X$ has dimension three, forcing $\dim U=3$. After an affine change of $X$ the three-dimensional eigenspace can have another eigenvalue.
- For $n=7$ and $s=10$, $7\le3\dim U$ and $\dim U\le3$, giving equality in the latter bound.

In all three cases the rank of $A$ equals the number of extra terms. Their output lines are therefore independent and give a direct sum decomposition of $U$. The extra terms are the projections of $A$ onto these lines. Let $S$ be the span of all $s$ pencil terms, $Q=S+\{M_y:y\in K\}$, and $W$ the span of all $r$ rank-one matrices.

**Coordinates outside the pencil.** Project $C$ onto the $r-s$ coordinates outside the pencil. Its kernel is exactly the image of $P$. For $s=8$ in degree six and $s=10$ in degree seven, a three-dimensional subcode of the kernel would have thirteen projective words of weight at least $n$, with weight sum at most $9s$. In both cases $13n>9s$. For $s=9$ in degree six, take a three-dimensional subcode of the kernel if one exists. Imposing zero at a coordinate in its support gives a two-dimensional subcode of support at most eight. The weight sum forces support exactly eight and a word of weight six, so the support-eight exclusion applies.

The projected code identifies with $K/P$ by evaluation and with $Q/S$ by sending the projected word of $Y$ to $M_Y+S$. Indeed the matrices are independent, so $M_Y\in S$ exactly when the outside coordinates vanish. In particular $\dim(Q/S)=n-2$. Since $\dim S=s$ and $\dim W=r$, we get the following dimensions.

| Degree | Length $r$ | Support $s$ | Outside coordinates | $\dim(W/Q)$ |
| --- | --- | --- | --- | --- |
| 6 | 14 | 8 | 6 | 2 |
| 6 | 14 | 9 | 5 | 1 |
| 7 | 17 | 10 | 7 | 2 |

Call a projective point of the projected code a *short direction* if its weight is at most two. We view these directions in $K/P$. For a parity check with $z$ zero columns, such projective words consist of the $z$ unit directions, two directions for each pair of zero columns, and one direction for each pair of proportional nonzero columns. The zeros thus contribute $z^2$ directions. With two check rows there are four possible nonzero projective column types. Among six columns this gives at least two short directions, and among seven columns at least three. For $z=0$ or $1$, the number of proportional pairs is at least the number of nonzero columns minus four. Add the unit direction when $z=1$. If $z\ge2$, the zero columns already give four directions.

For support nine in degree six the projected code has one check row on five coordinates. It has at least seven short directions, since $z^2+\binom{5-z}{2}\ge7$. We can also use their arrangement. Scale the nonzero check columns to $1$, and fix one index $j_0$ of a nonzero column. There is a basis consisting of the unit vectors $u_i$ at the zero columns and the differences $v_i=e_i-e_{j_0}$ at the other nonzero columns. The short directions are represented by
\[
u_i,\quad u_i+u_j,\quad u_i-u_j,\quad v_i,\quad v_i-v_j\quad(i\ne j\text{ in the pairs}).
\tag{3}
\]
The $u_i$ have weight one. Here $z\le3$, since a single nonzero parity-check entry would force an unused formula coordinate. The search tests the count of seven first and then checks (3) in $K/P$.

**Corrections to a slice.** For a representative $Y$ of a projective direction in $K/P$, every matrix in $M_Y+S$ has the form
\[
N=M_Y-D_Y-EA,
\tag{4}
\]
where $D_Y$ is diagonal in the basis $g_i$ and $E$ is diagonal in the fixed output lines of $U$. Subtracting the terms on the pencil leaves a matrix of rank at most the projected weight, with rank one at weight one. Trying the coefficients in (4) enumerates these matrices among all matrices of rank at most two in $Q\setminus S$. Changing $Y$ by an element of $P$ changes the diagonal coefficients and a scalar part of $E$, and scaling the direction scales the matrices.

For support nine in degree six the search may omit scalar $E$ for the corrections arising from short projected words. If $E=eI$, independence of the pencil terms forces the three extra coordinates at $Y$ all to equal $e$. On $\langle 1,X,Y\rangle$ each of these coordinates then restricts to the same form with values $(0,1,e)$. Its kernel is a pencil supported on at most eight coordinates, since the three-space uses at most $9+2$ positions and the three coordinates vanish together. This is impossible by the support-eight exclusion. The argument applies to any length-$14$ formula with the fixed pencil and hence also to the exchanged basis used below.

## 4. Enumerating short corrections

The programs use the power bases of the following quotient rings.
\[
\begin{array}{c|l}
n & \text{modulus}\\ \hline
6 & t^6+t^5+t^4+1\\
7 & t^7+t^2+2t+1
\end{array}
\]
In degree six the support-eight check finds an inverse for every nonzero element, and the support-nine implementation checks that successive powers of $t+1$ traverse the nonzero elements. The degree-seven `check_field()` does the same with powers of $t$. A nonzero cycle of length $3^n-1$ exhausts the nonzero elements, proving the field property. A field isomorphism transports a bilinear formula of the same length, so we can use these quotient models for $K$.

Field vectors are represented by ternary coefficients or by two bit planes for the coefficients $1$ and $2$. Rank and quotient tests use elimination over $F$.

**Generator and image choices.** An affine change $X\mapsto aX+b$ with $a\ne0$ preserves $P$, sends $D_X$ to $aD_X+bI$, and multiplies $A$ by $a$. Frobenius conjugation transports every slice, sending $M_x$ to $M_{x^3}$. Thus it is enough to take one $X$ per affine and Frobenius orbit and enumerate image spaces independently for each such $X$. Conjugating all matrices by $M_c$, $c\in K^\times$, fixes the multiplication slices and multiplies $U$ by $c$. Every scalar orbit of $U$ has a representative through $1$. The programs enumerate spaces through $1$, by spans of $1$ and one other point for dimension two and by echelon bases for dimension three. They compare translates through $1$ by dividing by each projective point of the space. The checks use 25 generator classes in degree six and 52 in degree seven, with 31 classes of two-dimensional images in degree six and 94 and 847 classes of three-dimensional images in degrees six and seven respectively.

Degree seven has one more reduction. Choose the normalized pencil with the least canonical generator among the eligible pencils of a hypothetical formula, allowing the preceding transformations. If a $\lambda$-block has dimension three, then at $X-\lambda$ three of the first seven coordinates vanish and all three extra coordinates remain active. This gives another word of weight seven. Normalize at $X-\lambda$ instead. The generator from the old input $1$ becomes $(X-\lambda)^{-1}$ and the support remains ten. Hence the least choice requires the canonical generator of $(X-\lambda)^{-1}$ to be at least that of $X$. This is the `basis_gate` in the degree-seven search. Every full basis has a three-dimensional block by (2), so the entire generator can be skipped when all three comparisons fail. Of the 52 generator classes, 39 pass at least one comparison.

### A two-dimensional image (degree six, support eight)

The degree-six `main` calls `support_eight::exclude()` first. The three inverse translates of $U$ in (2) must form a direct sum. It discards pairs $(X,U)$ without this property. Each translate has four projective points, giving six unordered pairs for its basis lines. There are likewise six pairs splitting $U$ for the extra terms.

For each choice of basis lines and each $Y$, first reduce the columns of $M_Y-D_Y$ modulo $U$. The $EA$ part vanishes in this quotient. The program lists the 130 two-dimensional subspaces of $K/U$ by pairs of distinct projective points and tabulates containment in them. At each basis line it tries the three choices of the diagonal coefficient, so a common two-space must belong to the intersection of the six resulting sets. Every column space of dimension at most two in the quotient is contained in a two-space. This test only removes impossible $Y$.

In `test_direction` the program then works in $K$. Identify each translate with $U$ by multiplication by $X-\lambda$ and use a common basis of $U$ to write the columns. For each of the nine diagonal assignments in a block let $T_\lambda:U\to K$ be that block of $M_Y-D_Y$ under the identification. The columns in (4) are those of $T_\lambda-E$ for the three blocks. They span the same space as the four columns of $T_1-T_0,T_2-T_0$ together with the two columns of $T_0-E$. The rank of the difference columns can be tested before choosing $E$. The program takes all $9^3$ block assignments and all nine choices of the two eigenvalues of $E$ in each fixed output split. It records the corrections of rank at most two. It passes a fixed pencil to the extension test when at least two distinct $Y$ give corrections.

### A three-dimensional image (degree six, support nine, and degree seven)

There are 39 labelled candidates for the lines of the domain basis. They have representatives $g=(X-\lambda)^{-1}u$, with $\lambda\in F$ and $u$ ranging over representatives of the 13 projective points of $U$. The labels retain the eigenvalue even if a line occurs in more than one group. For every $Y$ in a complement to $P$, up to sign, and every allowed diagonalizable $E$ on $U$, form the three possible columns for each label,
\[
(Y-\mu)g-Eu,\qquad \mu\in F.
\tag{5}
\]
An unordered basis of lines in $U$ and three eigenvalues specify $E$. There are 234 such bases and 2,109 distinct maps. The degree-six search uses the 2,106 nonscalar maps by the support-eight argument above. The programs tabulate each map with its compatible bases of eigenlines. For the complement to $P$, set the constant coefficient and the coefficient at the highest power occurring in $X$ to zero. This gives 40 directions of $Y$ in degree six and 121 in degree seven.

Group the labels by the projective points of their columns (5), keeping zero columns separately. A rank-two correction has columns on at least two distinct occupied points, which determine its image. For independent representatives $p,q$ the four points have representatives $p,q,p+q,p-q$. Their groups of labels, together with the zero labels, give all admissible basis lines for that image. Rank one uses a single point and rank zero uses only zero labels. The programs discard sets of labels that cannot contain a basis, using counts and upper bounds on their span. In particular the sum of the ranks of the labels in the three blocks bounds the rank of their union, because multiplication by $(X-\lambda)^{-1}$ preserves the rank within the block. The following cuts reduce the number of pairs of points tested.

- In degree six the required three-dimensional block can supply a pair if the correction has rank two on that block. If the image on the block has rank one, the corresponding point and the zero columns must together admit three independent labels in the block. The second point can then come from any block. If the zero labels already span a block, the program tries all occupied pairs.
- In degree seven, if the zero labels have span of dimension $b$, at least $7-b$ additional basis labels are needed. Let $m$ be the maximum bucket size. A line with $k$ points carrying at least two labels can supply at most $km+4-k$ labels from its nonzero points. If this forces at least one point with two or more labels, the scan uses a pair including such a point. If it forces at least two, the scan uses a pair of such points. The rank-two image depends only on the line, so one qualifying pair per line suffices.

From each retained set the program lists all independent subsets of the required size, with a three-dimensional block in degree six and with the block tests above in degree seven. It groups the occurrences by that domain basis and then by compatible output bases in $U$. In degree six a fixed split must support at least seven short directions and must admit the pattern (3). The pattern test `ShortPattern::possible` tries independent $u_i,v_i$ in the quotient with the $u_i$ from directions permitting rank-one corrections. It fixes the sign of the first $v_i$, since simultaneously negating the $v_i$ preserves the projective directions of their differences, and tries both signs for the others. The $u_i$ need no sign choices because both $u_i\pm u_j$ directions must occur. In degree seven the filter requires three distinct directions for a fixed split. For every split passing the filters, the search reconstructs $S,Q$ and tries all choices of (5) within the recorded images to recover the correction matrices. The dimension tests $\dim S=s$ and $\dim Q=s+n-2$ are necessary by independence and the projection argument.

This scan and the extension test for three-dimensional images are called by `support_nine::exclude(workers)` in the degree-six `main` and by `check_pencils(field, workers)` in the degree-seven `main`.

## 5. Extending the pencil

Fix a hypothetical rank-one basis of $W$ and hold its pencil terms fixed. Among rank-one bases of $W$ extending these terms, choose one that maximizes the number of outside terms in $Q$. Expressing the slices in the new basis still gives a length-$r$ formula. The pencil is unchanged because its slices are already in $S$. Its outside coordinates may change, but the code still has minimum weight at least $n$, and the projection and short-word arguments apply to it.

Every outside term in $Q$ is a rank-one correction, since independence puts it outside $S$. Suppose outside terms $R_i,R_j$ have the same nonzero projective direction modulo $Q$. Choose $\epsilon\in F^\times$ so that $R_i-\epsilon R_j$ vanishes modulo $Q$. The difference is in $Q\setminus S$ by independence and has rank at most two. If it had rank one, replacing $R_i$ by the difference would give a basis with more terms in $Q$. Thus the difference has rank two and occurs among the corrections. The corresponding projected word has two nonzero coordinates, at $i$ and $j$. In particular the exclusion of scalar $E$ for support nine applies to these differences as well as to individual terms in $Q$.

Every splitting of a rank-two matrix as a sum of two rank-one matrices is determined by the two output lines. They must be distinct and span the image. For each pair of lines in the image the program projects the matrix onto each along the other, giving both rank-one parts. It groups these parts by their common projective direction modulo $Q$, with a separate group for projection zero that also contains the rank-one corrections. This captures every outside term in $Q$ or in a repeated nonzero direction. The test takes spans modulo $S$, where the outside terms are independent. In the degree-six code the spans are seeded with $S$, so a threshold of $k$ modulo $S$ is checked at rank $s+k$. The degree-seven code stores the reduced matrices directly.

**One quotient dimension (degree six, support nine).** Here $\dim(W/Q)=1$. At least one of the five outside terms projects nontrivially. If exactly one did, its coefficient on every slice would be zero because all slices lie in $Q$. This would contradict minimality. The nonzero direction is therefore repeated. The zero group and the group for that direction must span at least five dimensions modulo $S$. In `FullPencil::excludes_completion`, the program tests their span for every nonzero group and finds that none reaches five.

**Two quotient dimensions (degree six, support eight, and degree seven).** In both cases $\dim(W/Q)=2$, so there are four nonzero projective directions in the quotient. If $d$ of them repeat, at most $4-d$ outside terms have a singleton direction. The zero group and the $d$ repeated groups must therefore span dimension at least
\[
r-s-(4-d)
\tag{6}
\]
modulo $S$. The checks exclude $d=0$ and $d=1$ by this inequality alone. For $d\ge2$, two repeated directions determine $W/Q$ inside the ambient quotient $\operatorname{End}_F(K)/Q$. Thus $W$ is the span of $Q$ and representatives of those directions. The program tries every pair of nonzero group directions. For support eight in degree six, it takes all groups on their line and tests the necessary rank threshold four modulo $S$, using $d\ge2$ in (6). In degree seven, it tests each subset of at least two groups on the line against the threshold $3+d$. The groups may contain additional rank-one matrices, so passing the rank threshold only identifies a candidate $W$.

For each $W$ still possible, the program determines the span of all its rank-one matrices. Fix an output line with representative $c$. The kernel of the linear map $b\mapsto cb+W$ from the row space to the matrix space modulo $W$ gives exactly the rows for which $cb\in W$. Eliminating the images of a row basis and tracking their combinations gives a basis of this kernel. The program accumulates the corresponding rank-one matrices over all output lines. The span never has dimension $r$. These tests are in `completion` and `rank_one_span` for degree six and in `Pencil::excludes_completion` and `has_rank_one_basis` for degree seven.

In degree six the support-eight exclusion rules out every length up to thirteen. The two-minimum-word result then reduces length fourteen to the excluded support-nine case. In degree seven every formula of length at most seventeen leads, after padding, to the excluded support-ten case.

## 6. Upper bounds

In degree six, view $K$ as a cubic extension of $\mathbb F_9$. Evaluate two quadratic representatives at five distinct elements of $\mathbb F_9$. The five products determine the degree-at-most-four product polynomial by interpolation, after which reduction modulo the cubic is linear. Each evaluation product in the quadratic extension of $F$ uses three products over $F$, by computing the two coefficientwise products and the product of the two coefficient sums. This gives fifteen.

In degree seven the following table gives eighteen terms. The first column is the coefficient vector of the form used on both inputs for this upper bound. The second is the output vector. Read each digit string in increasing order of the powers of $t$.

```text
0001211  0122210
0011112  2002020
0101222  0220220
0112000  0011221
0112121  0110201
0200000  1112101
0210011  2200222
1002122  2110112
1120111  1010010
1202222  0210122
1212120  2000021
2010121  2200220
2120220  1200222
2210100  2022120
2212022  2101211
2220021  1111110
2220210  2222222
2221111  1110022
```

For a pair of basis inputs $t^j,t^k$, multiply digits $j,k$ of each form, multiply the corresponding output by that scalar, and add modulo three. For all $0\le j,k\le6$ this gives the coefficient vector of $t^{j+k}$ reduced using $t^7=2t^2+t+2$. Bilinearity gives the formula on all inputs.

## Running the finite checks

The standalone verifiers are [gf729-lb15.cpp](../gf729/gf729-lb15.cpp) and [gf2187-lb18.cpp](../gf2187/gf2187-lb18.cpp). They read no files. The optional positive integer argument sets the worker count, which defaults to one. Each program prints `PASS` when every check succeeds and `FAIL` otherwise.

```sh
g++ -std=c++20 -O3 -pthread ../gf729/gf729-lb15.cpp -o gf729-lb15
g++ -std=c++20 -O3 -pthread ../gf2187/gf2187-lb18.cpp -o gf2187-lb18
./gf729-lb15
./gf2187-lb18
```

All full runs below completed on 8 December 2026 and exited with status zero.

| Compiler | Executable | Worker count | Output | Elapsed time |
| --- | --- | --- | --- | --- |
| GCC 14.2.0 | `gf729-lb15` | 24 | `PASS` | 20 min 21 s |
| GCC 14.2.0 | `gf2187-lb18` | 24 | `PASS` | 25 min 50 s |
| Clang 19.1.7 | `gf729-lb15` | 16 | `PASS` | 13 min 8 s |
| Clang 19.1.7 | `gf2187-lb18` | 32 | `PASS` | 14 min 5 s |
| GCC 14.2.0 | `gf729-lb15` | 32 | `PASS` | 8 min 9 s |
