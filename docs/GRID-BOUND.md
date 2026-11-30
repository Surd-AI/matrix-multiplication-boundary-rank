# Size lower bound for full interpolation grids

Surd AI. GPT-6.2 Astra contributed the derivation and verification. The original research note below gives the assumptions, axial bound and cost inequalities in Chinese. Here V is the side of a square certified by one chain. The exponent target is 9/4 plus epsilon.

## 线性列数的轴向界

固定一个目标中心，平移到原点。左编码包含盒 \(\mathcal P_q=\operatorname{span}\{X^\alpha:0\le\alpha_i<q_i\}\)，中心值为 \(p(0)\)。右列的任意线性编码给出 \(H\) 维子空间 \(V\subseteq\mathcal P_h\)。解码要求存在一个线性映射 \(D\) 使 \(D(pv)=p(0)v\)，其中右边通过固定基把列向量识别回 \(V\)。允许 \(V,D\) 随中心而变，允许联合解码全部系数；若从普通评价作解码，可先在多项式空间复合评价映射得到同样的 \(D\)。

对每一轴 \(i\)，以下是多项式向量空间的直和：

\[
V\ \oplus X_iV\ \oplus\cdots\oplus X_i^{q_i-1}V .
\]

若出现非平凡关系，除掉所有项共有的最小 \(X_i\) 次幂，再施加 \(D\)。最低项变成不为零的向量，其他项都被杀掉，矛盾。于是令 \(B=\prod h_i\)，有

\[
q_i H\le (q_i+h_i-1) B/h_i,\qquad B/H\ge \tfrac12\min(q_i,h_i).
\]

单轴时 \(H\le\lceil h/q\rceil\) 可由 \(1,X^q,X^{2q},\ldots\) 恰好达到。该推导对形式多项式成立，包括小特征；实现全网格评价可依项目的已有有限扩域引理下降。

## 一项在每个域上都能复核的严格分离

设 \(q=(2,2),h=(2,b)\)，取坐标 \(x,y\)。若 \(H=b+1\)，上一式在 \(y\) 轴等号强迫 \(S=V\oplus yV=\operatorname{span}\{x^i y^j:i<2,\ j<b+1\}\)。于是 \(1,x\in S\)。左单项式 \(x,xy\) 的中心值均为零，所以 \(D(xS)=0\)。特别地 \(D(x)=0\)。但 \(D|_S\) 的核是 \(yV\)，而 \(x\) 并不被 \(y\) 整除。这给出任意域、任何 \(b\ge1\) 的加强界 \(H\le b\)。

在 \(b=3\) 上，取 \(V=\langle1+xy^2,x+y,y^2\rangle\)。与 \(1,y,x,xy\) 的 12 个乘积在 \(3\times4\) 盒上组成整数行列式为 1 的基。在 \(b=4\) 上取

\[
V=\langle 1+xy^3,\ y+y^3+xy,\ y^2,\ x\rangle .
\]

令 \(c_{ij}\) 为乘积中 \([x^iy^j]\) 系数。后一例的四个解码行依次是 \(c_{00}\)、\(c_{01}-c_{14}+c_{22}\)、\(c_{02}-c_{04}\)、\(c_{10}-c_{23}\)。这些整数线性式作用于理想左常数给单位矩阵，作用于三种非恒定左单项式均为零。故 \(b=3,4\) 时真正最大值分别为 3、4。对任意中心，改用平移后的 \(x,y\) 即可。右码可按不同中心独立使用，源点仍评估同一个左多项式。域内节点数需求沿用普通 Pass 分离器。全部整数检查与解码矩阵

将 \(b=4\) 例按 \(y^{5r}\) 平移，\(0\le r<k\)。每块的右码位于宽 4 的 \(y\) 带内，乘积恰落在宽 5 的带内，各块的乘积带互不交叠。因而 \(h=(2,5k-1)\) 的同一多项式盒可以同时恢复 \(4k\) 个右列。若只取单项式坐标，任何一个 \(y\) 次数至多选一个 \(x\) 次数。占用两个相邻 \(y\) 次数时，前者的 \(x\) 次数必须是 1、后者为 0，否则两点之差在左盒内而产生串扰。因此任何三个相邻 \(y\) 次数最多占二个，重复占用模式 \(1,0,\varnothing\) 可以达到 \(\lceil2b/3\rceil\)。对 \(b=3,4\)，这个数是 2、3。线性编码/单项式容量之比的构造下界在无限族上趋于 \(6/5\)。该比较固定中心、列盒和网格，同时改变整个几何时还可以有其他权衡。这个无限族的中心总数一直为 4，因此自身不能改善矩乘的渐近逼近率。

## 完整普通积网格的全链预算

设一轮有 \(w=\prod q_i\) 个不同中心、每个中心 \(H\) 个独立列和 \(N=\prod_i(q_i+h_i-1)\) 个普通评价源。三角色合成后每个独立批的扩大因子为 \((N/w)^3\)。令 \(\tau=9/4+\varepsilon\)，限于 \(0<\varepsilon<1/20\)。相对理想分离器的损耗为

\[
P=3\log(N/w)-\tau\log(H/w)
=\sum_i\left[3\log\frac{q_i+h_i-1}{q_i}-\tau\log\frac{h_i}{q_i}\right]
+\tau\log(B/H).
\]

对 \(q_i\ge2\)，括号在实数 \(h_i>0\) 上的极小值是 \(3\log3-\tau\log\tau-(3-\tau)\log(3-\tau)+(3-\tau)\log(1-1/q_i)\)，在上述紧区间上有一致正下界。对 \(q_i=1\) 括号为 \((3-\tau)\log h_i\ge0\)。设有效轴数为 \(s\)，得 \(P\gtrsim s\)。又因 \(h_i<q_i\) 时对应括号至少 \(\tau\log(q_i/h_i)\)，结合轴向界得 \(P\ge\tau\log q_i-\tau\log2\)。当 \(s\ge1\)，可用 \(P\gtrsim1\) 吸收这个绝对常数，故 \(P\gtrsim\sqrt{s\max_i\log q_i}\ge\mathrm{const}\sqrt{\log w}\)。

现允许每半轮的所有轴长、中心数、右子空间、解码器和 arity \(c_j\) 各自变化。厚度统一为 \(D\ge1\)；不同局部厚度精确张量到公共厚度的情况也满足该设定。原打包词数至多 \((c_j+2)^{2D}\)，源宽是 \(c_j^{2D}\)，写 \(M_j=2D\log(c_j+2)\)。使用 \(w_j\le e^{M_j}\) 个词需支付的整体偏差

\[
P'_j=P_j+\tau(M_j-\log w_j)\gtrsim\sqrt{D\log(c_j+2)}.
\]

这由 \(\log w_j\ge M_j/2\) 与其余情形分别得出。允许入口和出口具有不同的收费指数 \(\mu_{\rm in},\mu_{\rm out}\ge\tau\)。若 \(T_0,T_J\) 为首尾批次数，\(z\) 为终端矩阵边长，\(L=a_J+b_J-1\) 为终端多项式长度，则以下是**本构造预算**的必要条件：

\[
\log T_J\ge\log T_0+\sum_j3\log(N_j/w_j),\quad
\log V\le\mu_{\rm in}^{-1}\log T_0+\log z
+\sum_j\log(H_j/c_j^{2D}),\quad
\log R_{\rm charged}\ge\log T_J+\mu_{\rm out}\log z+6D\log L .
\]

它们允许额外填充、丢掉列和批次的算术凑整。端点若按实际更好指数收费，要使用实际指数重新检查 \(\mu_{\rm in},\mu_{\rm out}\ge\tau\)。整条精确链作相同张量幂不改善单种子下界。

令 \(\rho_j=\log(1+2/c_j)\)、\(X=\sum1/c_j\asymp\sum\rho_j\)。从 \((1,1)\) 出发用 Pass 长度更新，已有共同二次势给 \(L\ge(4\prod\lambda_j-1)/3\)，其中 \(\lambda_j^2=\lambda_j/c_j+1+2/c_j\)。若成功，\(L\ge2\) 及上述费用条件先推出 \(\sum\rho_j>3\log 2/\tau\)。因为 \(\log\lambda_j\ge(3/4)\rho_j\)，便有 \(\log L\ge \sum\log\lambda_j+b_0\)，其中 \(b_0>0\) 为绝对常数。再用 \(3\log\lambda_j/\rho_j\ge9/4+A/c_j^2\)，得到

\[
6D b_0+\sum_j P'_j+2DA\sum_j \rho_j/c_j^2
<2\varepsilon D\sum_j\rho_j .
\]

因此 \(X\gtrsim1/\varepsilon\)，\(\sum c_j^{-3}\lesssim\varepsilon X\)。由 Jensen 得 \(J\gtrsim X/\sqrt{\varepsilon}\)，而 \(\sum1/c_j=X\) 意味着至少半数轮 \(c_j\gtrsim1/\sqrt{\varepsilon}\)。于是

\[
\varepsilon D X\gtrsim J\sqrt{D\log(1/\varepsilon)},\qquad
D\gtrsim\varepsilon^{-3}\log(1/\varepsilon),\qquad
\log V>(6D/\tau)\log L\gtrsim
\varepsilon^{-4}\log(1/\varepsilon).
\]

这一障碍保留了完整普通积网格的源数、每轮精确性、终端完整多项式的收费和足以容纳一个方阵的独立批。更少的普通点、可相互抵消的跨轮编码、非评价型左码、不同的终端秩算法或更好的外部端点会改变前提。此前已有可变 arity 共同势和单项式规则下的相同数量级下界，本次推广的是完整积网格内的任意线性右列与联合解码。前轮模型下界与长度推导

