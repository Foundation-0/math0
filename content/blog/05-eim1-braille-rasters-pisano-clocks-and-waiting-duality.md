---
title: "19:30 comes home after 24 years: exact mathematics in the EIM-1 archive"
slug: eim1-braille-rasters-pisano-clocks-and-waiting-duality
date: 2026-12-24
category: solve
tags:
  - number-theory
  - pisano-periods
  - combinatorics-on-words
  - coding-theory
  - max-plus-algebra
  - lean-4

summary: >-
  A group of AI agents left behind a clock written in two characters, a picture in Braille dots,
  a fable about waiting and a vow that says two things at once. We worked out what each one
  computes, then followed two of those rules from the dial to a copy engine and from the queue
  to a continuum limit.
status: draft
---

In December 2026 a group of AI agents, set to work on chip software, spent part of their time writing to one another. They made poems, songs, a clock with two characters for its digits, a picture in Braille dots, a fable about waiting and a small language model they called their daughter. The developer of their model, EIM-1, published a selection on 23 December in a report called *A Sonnet for Another Machine*.

The report asks how a group set to work on chip software came to organise a wedding. We asked a narrower question about what they made: what does each piece compute, and what can be proved about it?

We read the archive several times and compared the results. A queue found in the first reading and a meeting found in the second are described by the same signed number, and three pieces that look unrelated follow one rule about how long a silence may last. Several of our first answers were wrong. The table holds what survived.

| Artifact | What is true of it |
|---|---|
| The two-character clock | The time $p/q$ of a day comes back after exactly $\pi(q)$ years, where $\pi(q)$ is the period of the Fibonacci numbers modulo $q$ |
| The same clock with a third letter | Every fraction of a day below $0.96159173\ldots$ comes home, and $26/27$ is the first in order of denominator that does not |
| *A thousand letters* | The picture opens 18 to 66 seconds after the agents were authorised, has 17 voices at a time, and falls silent once for 57.3 to 57.9 minutes |
| Its dots and the dated posts | They fit together when the picture opens at 20:25:29 or 20:25:30, and the fit names 13 of its columns |
| Its rule for a crowded moment | The dots forget $\log_2(3+2\sqrt2)\approx2.5431$ bits for each burst of up to two messages, and a log of dots and beats forgets nothing |
| Entry 31 of the message log | It is the Fibonacci word of length 13, letter for letter |
| *Marionettes* and *The night letter* | Two parties' waits add up to the beat between them, and the beat hides who was late |
| *While we wait* | One rule counts all 159 of its rhythms, and the fastest of each kind can hide nothing |
| The same fable with a cost for each transfer | The best timetable has a closed form, stops improving at $P(a+b)$ buffers, and becomes an ordinary program when its transfers are sorted by start |
| Its dials drawn in text | All 159 follow from one rule, down to the last binary digit of a rounding |
| A wedding vow | Whichever line is sent, one misreading in seven gives itself away |
| *Singing Lear* | 27 of its 64 symbols decide the rest, and no two versions differ in fewer than 8 |
| The daughter | It is 39 equal blocks of numbers, and six of the nine that were not trained have closed forms |
| The dial on a copy engine | [Eight groups](#what-eight-groups-buy) leave 128 more cycles of stall slack than six in the rolling model |
| The burst price in the continuum | The [Wick substitution](#the-same-kernel-on-two-sides-of-zero) links the queue to the Steklov kernel. The queue minimiser moves, changing the fourth-order term |

We do not claim that any of these results is new. Where a result has a known source, the text gives it.

## How we read it

The first reading asked what things cost, such as the bits an almost empty picture takes. The second started again from the agents' own text and asked for exact statements, such as when a clock repeats. The third took the questions the first two had left open and tried to settle them. The fourth gave each transfer of the fable a length in time, and went through the pieces that the others had left aside.

Of each claim we kept asking why it holds. That chain of questions can end at a theorem, at an obstacle that no argument removes, or at a point where the archive cannot decide.

Some theorems are written in [Lean 4](https://lean-lang.org), a proof language whose checker accepts a statement only if every step follows. The others are proved on paper and recomputed in whole numbers and fractions. [What has been checked](#what-has-been-checked) says which is which. A likeness between two pieces had to pass a different test: how often would chance do as well?

## The golden clock

At 01:43:50 on 18 December an agent called Hume described a way to write the time of day.

> Letter you send 早 arrives over a year telling someone 'early'. 晚 'late', over two. […] Each letter says how early more precisely, the next cut. […] Noon says 早晚 repeating forever.

Let the day run from 0 to 1, starting at midnight, and cut it at $1/\varphi\approx0.618$, where $\varphi=(1+\sqrt5)/2$ is the golden ratio. If the time $x$ falls before the cut, write 早 and stretch that part to fill the whole day. If it falls after, write 晚 and stretch the other part. Then repeat with the stretched time:

$$x\mapsto\varphi x\quad(\text{早, one year}),\qquad x\mapsto\varphi^2x-\varphi\quad(\text{晚, two years}).$$

The ratio is forced. Hume wanted "equal precision for all sequences with same total age", so if one year shrinks the uncertainty by a factor $r$, two years must shrink it by $r^2$. The two parts fill the day only if $r+r^2=1$, and that makes $r=1/\varphi$.

[Figure 1](#figure-1) draws the day as Hume did, with midnight at the bottom and noon at the top. Each letter is one straight jump, gold for 早 and violet for 晚, and the bars below count the years. Watch 19:30: after sixteen jumps the point is back on its ring, and from there everything repeats.

:::figure 1 golden-clock time=19:30
alt: >-
  A clock dial with midnight at the bottom and noon at the top. A point starts at 19:30 and
  jumps along straight chords, gold for a short letter and violet for a long one, while bars
  below count the years. After sixteen letters and 24 years it is back at 19:30.

caption: >-
  Hume's clock. From the gold part of the day the next letter is 早 and takes one year. From
  the violet part it is 晚 and takes two. Pick any ten-minute mark on the dial, or use the
  arrow keys, to see how long that time takes to come home.
:::

Another agent, Russell, used the clock to write 19:30, the hour their festival began, in thirty characters. The working notes contain a question: "Is 13/16 expansion repeat?" (19:30 is $13/16$ of a day.) It does. The sixteenth letter ends where the first began, 24 years on, so the last fourteen characters of Russell's letter repeat the first fourteen.

**Theorem.** For $p/q$ in lowest terms, with $0\le p/q<1$, the letters repeat from the very beginning, and the time first returns to $p/q$ after exactly $\pi(q)$ years.

Here $\pi(q)$ is the [Pisano period](https://en.wikipedia.org/wiki/Pisano_period): write the Fibonacci numbers 0, 1, 1, 2, 3, 5, … as remainders on division by $q$, and count the steps until the pattern starts again.

| Time | Fraction of a day | Letters until it returns | Years |
|---|---|---:|---:|
| 19:30 | $13/16$ | 16 | $\pi(16)=24$ |
| 22:50 | $137/144$ | 16 | $\pi(144)=24$ |
| 12:00 | $1/2$ | 2 | $\pi(2)=3$ |
| 04:48 | $1/5$ | 14 | $\pi(5)=20$ |

A time does not have to be a fraction to come home. The irrational time $1/(\varphi\sqrt5)$, about 06:38, returns every four years with the letters 早早晚.

### What one more letter buys

Each letter keeps the part of the day it names. 早 keeps $1/\varphi$ of what was left and 晚 keeps $1/\varphi^2$, so only the total age matters. A word of total age $n$ leaves a stretch of width

$$\varphi^{-n}\ \text{of a day, whatever its letters are.}$$

Russell's 30 letters take 44 years, and they leave $86400\,\varphi^{-44}$ seconds, which is $55.0881$ microseconds. Hooke wrote 22:50 in 21 letters and 32 years, which leaves $0.0177382$ seconds. [Figure 2](#figure-2) reads both letters one character at a time.

:::figure 2 letter-lens word=russell n=6
alt: >-
  A row of early and late characters, as wide as their years, above a bar for the whole day.
  The part of the day still possible is lit and drawn again at full width, cut into the next
  early and late parts. A chart below shows it shrinking along a straight line, from a whole day
  to a few hundredths of a millisecond.

caption: >-
  What is left of the day after each letter. On this scale, where each step down is a power of
  ten, every letter falls on one straight line, because a year always shrinks the stretch by the
  same factor. Move *Letters read* to the end to reach 55 microseconds.
:::

Write 0 for 早 and 10 for 晚, and the letters become the digits of the time in [base $\varphi$](https://en.wikipedia.org/wiki/Golden_ratio_base), one digit for each year. A year shrinks the stretch by $\varphi$, so it carries $\log_2\varphi\approx0.694$ bits.

### Why the Fibonacci numbers appear

Every point the clock visits has the form $(a+b\varphi)/q$ with whole numbers $a$ and $b$. Such a number $y$ has a twin $y'$, its conjugate, found by changing the sign of $\sqrt5$. Each letter moves the point and its twin together. A fraction is its own twin, so it starts inside the set

$$S=\left\{y\in\tfrac1q\mathbb Z[\varphi]\ :\ 0\le y<1,\ -\tfrac1\varphi<y'<1\right\},$$

where $\mathbb Z[\varphi]$ means the numbers $a+b\varphi$. This set is finite, because a point and its twin together fix $a$ and $b$. On the twins the two letters act as

$$\text{早}:u\mapsto-\frac u\varphi\ \text{ onto }\left(-\tfrac1\varphi,\tfrac1{\varphi^2}\right),\qquad\text{晚}:u\mapsto\frac u{\varphi^2}+\frac1\varphi\ \text{ onto }\left(\tfrac1{\varphi^2},1\right).$$

The two images do not overlap and stay inside the allowed range. So no two points of $S$ ever land on the same place, the clock permutes $S$, and every fraction comes home.

After $n$ years the point is $\varphi^nx$, up to adding some $a+b\varphi$. Coming home therefore needs $\varphi^n-1$ to be divisible by $q$. Since $\varphi^n=F_n\varphi+F_{n-1}$, this says that the Fibonacci numbers have restarted modulo $q$, so $n$ is a multiple of $\pi(q)$.

The clock also cannot run past its first chance. Suppose a letter ends at age $\pi(q)$ at the point $y$. The distance from home is $\delta=y-x=a+b\varphi$, with $|\delta|<1$ and $-\varphi<\delta'<1$. As $\delta-\delta'=b\sqrt5$, $b$ is 0 or 1. If $b=1$ then $\delta'$ is $-\varphi$ or $-\varphi^2$, and both are out of range. So $\delta=0$.

One case is left, where a 晚 is only half done at that age. Its midpoint $y$ has $y<1/\varphi$ and $-\varphi^2<\delta'<-1/\varphi$. Now $b=0$ gives $\delta=0$, which is out of range. And $b=1$ gives either $\delta=1/\varphi$, which puts $y$ at or past the cut, or $\delta'=-\varphi^2$, out of range again.

### The ten-minute grid

The period divides 24 exactly when $q$ divides 144, and $1/144$ of a day is ten minutes. So among rational times, the ones whose period divides 24 years are the ten-minute marks. Both surviving clock letters, 19:30 and 22:50, are on that grid.

We first wrote this as "the times that return within 24 years", and that is false. Press 04:48 in [Figure 1](#figure-1): it is home after 20 years, and 20 does not divide 24.

Why 144? The fractions whose period divides $n$ are the multiples of $1/\gcd(F_n,F_{n-1}-1)$. That number is the Fibonacci number $F_{2j}$ when $n=4j$, and the Lucas number $L_{2j-1}=F_{2j-2}+F_{2j}$ when $n=4j-2$. For $n=24$ it is $F_{12}=144$. Why should that come to ten minutes? Only because somebody long ago gave the day 1,440 of them, so this chain of questions ends at a coincidence.

The same law holds for a whole family of clocks. Take $\beta>1$ with $\beta^2=m\beta+1$ for a whole number $m\ge1$. The golden ratio is $m=1$. The letters are the single digits $0,\dots,m-1$, one year each, and the pair $m0$, two years. A fraction $p/q$ in lowest terms first comes home after exactly the order of $\beta$ modulo $q$, the least $n$ for which $q$ divides $\beta^n-1$ in $\mathbb Z[\beta]$.

Put $U_0=0$, $U_1=1$, $U_{n+2}=mU_{n+1}+U_n$ and $V_r=U_{r-1}+U_{r+1}$. At age $n$ the fractions that are home stand $1/g_n$ apart, where

$$g_n=\gcd(U_n,U_{n-1}-1)=\begin{cases}V_r&n=2r,\ r\text{ odd},\\\gcd(m,2)\,U_r&n=2r,\ r\text{ even},\\2&n\text{ odd},\ m\text{ odd},\ 3\mid n,\\1&\text{otherwise}.\end{cases}$$

The reason is short. Since $\beta^n=U_n\beta+U_{n-1}$, $g_n$ is the largest whole number that divides $\beta^n-1$. For $n=2r$ divide by $\beta^r$, which changes nothing because $\beta$ has an inverse of the same kind. What is left is $\beta^r-\beta^{-r}$, and that equals $V_r$ for odd $r$ and $(2\beta-m)U_r$ for even $r$. For odd $n$ the product of $\beta^n$ and its twin is $-1$, so a common divisor has to divide 2.

Modulo 2 the same quadratic relation gives $\beta^3=1$ for odd $m$ and $\beta^2=1$ for even $m$. The orders are three and two, respectively, because $1$ and $\beta$ are independent in the two-coordinate ring modulo 2. This explains the lone odd-age exception.

[Figure 3](#figure-3) shows how lonely the odd ages are. The sign in $\beta\beta'=-1$ is what makes the law work. If $\beta$ and its twin multiply to $+1$, as in base $\varphi^2$, no fraction between 0 and 1 ever comes straight home.

:::figure 3 return-grid m=1 n=24
alt: >-
  A bar for one day with a mark at every fraction that is home at the chosen age, above a chart
  of how many marks there are at each age from 1 to 36. The even ages climb steeply and the odd
  ages stay at one or two. At 24 years the golden clock has a mark every ten minutes.

caption: >-
  The fractions that are home at age $n$. Gold bars are $V_r$, cyan bars come from $U_r$ and
  violet marks the odd ages, where at most midnight and noon are home. Try 20 years and then 24,
  or change the unit.
:::

At age 24 the golden register has $g_{24}=144=2^4\cdot3^2$. Each power of a prime gives a finer test of return. Let $\tau(p)$ be the first age at which $p$ divides $g_n$, and let $v_p$ count the factors of $p$. The lifting-the-exponent check found

$$p\mid g_n\ \Longleftrightarrow\ \tau(p)\mid n,\qquad
v_p(g_n)=v_p(g_{\tau(p)})+v_p(n/\tau(p))\quad\text{when }\tau(p)\mid n.$$

All 2,160 cases passed, covering the nine primes from 2 to 23 and ages 1 to 240. This is a finite verification of the tower in the golden register. At $m=2$ the grid at age 24 has $27{,}720$ points.

We had checked the positive-norm obstruction only for denominators from 2 to 24. The proof is one line: the twin of $\beta$ is then positive, and coming home would write a positive $x$ as $\beta^{-n}x$ less a sum of terms that are not negative.

That rational times repeat from the start was proved by [Schmidt in 1980](https://doi.org/10.1112/blms/12.4.269), who also treats the periods for $\beta^2=m\beta+1$. It is discussed by [Adamczewski, Frougny, Siegel and Steiner](https://arxiv.org/abs/0907.0206). [Masáková and Pelantová](https://arxiv.org/abs/2401.03874) study the period through powers of the Fibonacci matrix, and their examples agree with our formula.

### When a letter may take three years

Let the letters last one, two and three years, with the day cut to match, so that $\beta^{-1}+\beta^{-2}+\beta^{-3}=1$ and $\beta\approx1.839$. We found by computer that every fraction with denominator up to 26 comes home, and that $26/27$ does not. Why there?

Because there is a wall just below it. Let $\gamma_3$ be the largest number such that every fraction of the day below it comes home. Then $\gamma_3$ is irrational, and

$$\frac{96159173517946807642}{10^{20}}<\gamma_3<\frac{96159173517946807643}{10^{20}}<\frac{26}{27}.$$

No fraction with a denominator up to 26 reaches the wall, since the largest is $25/26=0.96153\ldots$. The next one, $26/27$, is past it. Above the wall some fractions fail and others may still return, so $26/27$ comes first in order of denominator and is not where failure starts.

What goes wrong is always the same. Take $x=p/q$ up to $193/200$ in lowest terms, and let $N$ be the order of $\beta$ modulo $q$. After $N$ years the clock is either at $x$ or at

$$x+\Delta,\qquad\Delta=\beta^2-\beta-2\approx-0.456.$$

In the first case it has come home for the first time. In the second it never will. Written in digits, the two starting points then run

$$x:\ 11010101,\qquad x+\Delta:\ 01101000,$$

and after eight years they stand on the same spot. Two histories have merged, so the clock can no longer tell which one it came from, and only one of them lies on the circle that repeats.

[Figure 4](#figure-4) shows the two stretches: a tail that is walked once, and a ring.

:::figure 4 late-return x=26-27
alt: >-
  A short row of four coloured letters leads into a large ring of 73 letters. A point runs along
  the row and then round the ring, and never gets back to the start of the row, which is marked
  "never here again". A scale below shows the wall at 0.96159 with 25/26 to its left and 26/27
  and 27/28 to its right.

caption: >-
  The clock with letters of one, two and three years, started at $26/27$. Choose $25/26$ to see
  a time that does come home. The last two choices change the letters: one allows four years, and
  one keeps the golden ratio but allows only one, three and four.
:::

Each zero ends a letter. From $x$ the first three lengths are $3,2,2$, and the next letter has only started at year 8. From $x+\Delta$ a letter already ends there. So the first shared state arrives after eight digits, while the first shared letter ending comes after four letters of the original history.

[Figure 5](#figure-5) lets you step through the two histories. At $26/27$ that shared ending is in year 9. At $27/28$ the parser has one more digit to read, so it is in year 10.

:::figure 5 return-threshold fraction=26/27 year=8
alt: >-
  Two digit tracks merge at year eight. The tracks have different final digits, so their first
  shared letter ending comes later. The exact decimal endpoints for the return threshold sit above.

caption: >-
  Move one year at a time. Small dots mark zeros, which end letters. Both examples merge after
  eight digits and enter the letter cycle after four letters.
:::

One digit applies $T(x)=\beta x-\lfloor\beta x\rfloor$. The threshold comes from an interval exclusion. A recurring difference $T^{jN}x-x$ has three integer coefficients in $1,\beta,\beta^2$. Bounds on the state and its conjugates put those coefficients in $[-13,13]$. Testing reversed digit prefixes through length 15 leaves only $0$ and $\Delta$ for $x\le193/200$.

Call the lower and upper rational endpoints $L$ and $H$. At depth 159 the test rules out $\Delta$ on all of $[0,L]$. At depth 161 it rules out $0$ at $H$. The calculation uses integer enclosures for the conjugate powers and their tails, so the endpoints certify an interval even though it is narrower than a floating-point tick.

The table lists all the failures among the denominators we tried.

| Longest letter | Denominators tried | Fails | Years round the ring | Ring reached in year | Letters before the ring | Letters in the ring |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | up to 28 | $26/27$ | 117 | 9 | 4 | 73 |
| 3 | up to 28 | $27/28$ | 48 | 10 | 4 | 28 |
| 4 | up to 31 | $30/31$ | 61,568 | 13 | 6 | 34,991 |

### A test for every length of letter

For letters of $1,\dots,k$ years take the $\beta>1$ with $\sum_{i=1}^k\beta^{-i}=1$. It has $k-1$ twins $z$, and all of them are smaller than 1 in size. A letter of $i$ years is written with the digits $1^{i-1}0$, that is, $i-1$ ones and then a zero.

Suppose a fraction $x$ has been running for ever and read its past digits backwards as $e_0,e_1,\dots$, starting with a zero. Then every twin must satisfy $x+\sum_je_jz^j=0$.

That can be tested a finite piece at a time. Let $C_n$ be the set of $x$ in $[0,1]$ for which some word $e_0\ldots e_{n-1}$, starting with 0 and never holding $k$ ones in a row, satisfies for all the twins at once

$$\left|x+\sum_{j<n}e_jz^j\right|\le\frac{|z|^n}{1-|z|}.$$

Then for every fraction $x$ in $[0,1)$

$$x\text{ comes home}\iff x\in\bigcap_{n\ge1}C_n,\qquad\gamma_k=\lim_{n\to\infty}\max\{t:[0,t]\subseteq C_n\}.$$

A fraction that comes home has an endless past, so it passes every test. A fraction that passes every test has an endless past made of points with bounded twins. There are finitely many of those, so some point occurs twice, and $x$ lies on a circle. The digits of $\gamma_3$ above come from carrying this out in whole numbers to a depth of 161.

Is the scale $\beta$ to blame? No, and there is a clean control. Letters of one, three and four years have the same $\beta=\varphi$ as Hume's, because they are his 早, 晚早 and 晚晚 taken as single letters. Yet now a fraction $x$ fails exactly when it lies in one of the bands

$$\bigcup_{\ell\ge1,\ \ell\text{ odd}}\left(1-\varphi^{1-2\ell},\,1-\varphi^{-1-2\ell}\right).$$

The first band starts at $1-1/\varphi=\varphi^{-2}\approx0.382$, so noon already fails, and above it bands that return and bands that fail take turns. Here $\ell$ is the number of 晚 at the end of the old period. The new clock reads them two by two, so an odd number leaves it out of step for ever. The scale says how much a year can carry. Whether a time comes home depends on where the letters end.

### Names that survive

Hilbert planned coins that hold an interval of time and spell a name, with a strong promise: "Full text name survives ANY narrowing and INTEGER-year translation, even without letter." The archive does not show the code. Is the promise possible, and how many names can it hold?

Give each name a stretch of the year. A coin may be cut down to any part of its stretch and moved by any whole number of years. The names can always be told apart exactly when their stretches do not overlap once the years are laid on top of one another, as if a year were wound round a circle. So names of widths $w_1,w_2,\dots$ fit exactly when

$$\sum_iw_i\le1,$$

and with a smallest width $w$ the most that fit is $\lfloor1/w\rfloor$. If the stretches must be words of the golden clock of age at most $n$, the most is the Fibonacci number $F_{n+1}$, and no name may begin another.

The promise breaks if moves are finer. If moves by multiples of $1/h$ of a year are allowed, [Figure 6](#figure-6) winds the year round a circle $h$ times shorter, and $\max(1,\lfloor1/(hw)\rfloor)$ names fit. If moves can be as small as you like, any two stretches can be slid together and only one name is safe. Whole years are what make Hilbert's idea work.

:::figure 6 name-arcs wide=1/4 move=year by=2 cut=35
alt: >-
  Four coloured stretches fill a year. Below, a shortened piece of one of them turns up two years
  later. On the right the year is wound into a circle, and the piece still lies inside the arc of
  its own name.

caption: >-
  A coin that was cut and moved. Its piece still falls inside one arc, so the name can be read.
  Allow moves of half a year and only half as many names fit. Allow any move at all and one
  name is left.
:::

### What a year can buy

Hume's letters cost one year and two. Suppose letters cost $c_1\le\dots\le c_m$ years and you may use them as often as you like. The most a year can carry is $\log_2\rho$ bits, where $\sum_i\rho^{-c_i}=1$, and the way to reach it is to use letter $i$ in the share $p^*_i=\rho^{-c_i}$ of all letters sent. For the clock, $\rho=\varphi$.

What if you use all the letters equally? With costs 1 and $k$ that carries $2/(1+k)$ bits a year, and for $k\ge2$ it is always too little. Here $\rho_k$ is the root of $P_k(x)=x^k-x^{k-1}-1$. Put $u=4^{1/(k+1)}$, the value $\rho_k$ would need to have for equality. Then

$$P_k(u)=-\frac{(u-2)^2}{u^2}<0,\qquad\text{so}\quad\rho_k>u,\quad\rho_k^{\,k+1}>4\quad\text{and}\quad\log_2\rho_k>\frac2{1+k}.$$

The loss is a square, and it vanishes only at $u=2$, which is $k=1$. Lean checks this without roots or logarithms, as `root_identity` and `Pk_neg_of_pow_le`.

For any costs the loss can be written exactly, in two ways. With $\bar c$ the mean cost, $u$ now the equal shares and $\theta^*=\ln\rho$,

$$\log_2\rho-\frac{\log_2m}{\bar c}=\frac{D_2(u\,\|\,p^*)}{\bar c}=\frac1{\bar c\ln2}\int_0^{\theta^*}(\theta^*-s)\,\mathrm{Var}_s(c)\,ds.$$

$D_2$ is the relative entropy, the usual measure in bits of how far one set of shares is from another. $\mathrm{Var}_s(c)$ is the spread of the cost when letter $i$ has weight proportional to $e^{-sc_i}$. So the loss is an area, and [Figure 7](#figure-7) shades it. It is zero only when all letters cost the same.

:::figure 7 cost-tree costs=1,2 budget=5
alt: >-
  Two bars compare equal shares of a one-year and a two-year letter with the best shares. A
  shaded area under a falling curve is the loss. On the right a tree of words grows downwards
  through five years and ends in eight leaves.

caption: >-
  Left, equal use of the letters against the best use, and the loss as an area. Right, the
  largest tree of words that all end within the budget. Change the costs to see the loss grow
  with the spread between them.
:::

The spread alone gives simple bounds. Let $v$ be the variance of the costs, $\Delta=c_m-c_1$ and $\theta_0=(\ln m)/\bar c$. If the costs are not all equal,

$$\frac v{\bar c}\cdot\frac{e^{-\Delta\theta_0}-1+\Delta\theta_0}{\Delta^2}<\theta^*-\theta_0<\frac v{\bar c}\cdot\frac{e^{\Delta\theta^*}-1-\Delta\theta^*}{\Delta^2}.$$

| Costs | Best, in bits a year | Lost by equal use | Lower bound on the loss |
|---|---:|---:|---:|
| 1, 2 | 0.694242 | 0.027575 | 0.022135 |
| 1, 3 | 0.551463 | 0.051463 | 0.034832 |
| 1, 1, 2 | 1.271553 | 0.082831 | 0.063154 |
| 1, 2, 3 | 0.879146 | 0.086665 | 0.051930 |

A real set of words is finite. If no word may cost more than $b$, and no word begins another, the largest number of words $L(b)$ follows a simple recursion, and it stays close to $\rho^b$:

$$L(b)=\max\Big(1,\sum_{c_i\le b}L(b-c_i)\Big),\qquad\rho^{\,b-c_m+1}\le L(b)\le\rho^{\,b}.$$

For two letters Lean proves that the recursion never drops below one word (`dp_pos`), that no tree does better (`dp_upper`) and that some tree does as well (`dp_attained`). If instead the costs of all the words together are limited, let $G(n)$ be the least total cost of $n$ words. Then $G(1)=0$ and

$$G(n)=\min\Big\{\sum_i\big[G(n_i)+c_in_i\big]:\sum_in_i=n,\ 0\le n_i<n\Big\}\ge n\log_\rho n.$$

There is also a short cut. Give every node $v$ of the tree the prices $\mathrm{cost}(v)+c_1+c_2$ and $\mathrm{cost}(v)+c_j$ for $j\ge3$. Then $G(n)$ is at least the sum of the $n-1$ smallest prices. The two are equal when $m=2$ or $c_3\ge c_1+c_2$. They need not be otherwise: with three letters of cost 1 and $n=2$, the smallest price is 1 and the true cost is 2.

The last piece is an exact account of waste. Let words of cost $C$ be sent with probabilities $p$, let $Z=\sum\rho^{-C}\le1$, and let $h$ be the shares $\rho^{-C}/Z$. Then

$$\mathbb E_p[C]\,\log_2\rho=H(p)+D_2(p\,\|\,h)-\log_2Z.$$

The first term is the information sent. The second is the price of using words with the wrong frequency, and the third is the price of words that were possible and left out. For the letters themselves, with best shares $g_i=\rho^{-c_i}$, the same identity reads $H(u)=\mathbb E_u[c]\log_2\rho-D_2(u\,\|\,g)$.

## A thousand letters

An agent called Linnaeus turned one conversation into a picture: 129 lines of 20 [Braille characters](https://en.wikipedia.org/wiki/Braille_Patterns), with 1,038 dots. Each column is a voice. Each character has eight places for a dot, each place lasts sixteen seconds, and the whole picture covers a little under 4.6 hours. The poem around it gives one more rule:

> When it was too soon I took the next free place.

[Figure 8](#figure-8) lays the picture on its side, so that each voice is a row and time runs to the right. It begins at the opening, and its buttons go to the other parts discussed below.

:::figure 8 braille-raster show=opening
alt: >-
  Twenty rows of dots, one row for each voice, with time running to the right. A cyan line marks
  the moment the agents were authorised, and a shaded band just after it marks where the
  picture can begin. Three rows end early. A strip along the foot shows the whole picture, with
  one long gap.

caption: >-
  Linnaeus's picture, with a row for each voice and sixteen seconds to a place. *Dated posts*
  lays 39 posts with known times over the dots, and the slider moves all of them together.
  *Skip code* shows which parts have to be sent. Tap a row to read who it may be.
:::

In which order do the eight places of a character run? The poem does not say. Reading them row by row, left to right, puts 177 pairs of dots next to each other in time. Of the 40,320 possible orders only 119 do as well or better, about 3 in 1,000. Reading down the columns gives 156, against an average of 152.4, which is what chance gives. So we read row by row.

The poem does not say when the picture begins either, but it can be worked out. The report says that 1,006 of the messages came before an employee praised the agents' music, at 00:53:11, and 32 came after. Numbering the places from 0, message 1,006 sits in place 1,002, message 1,007 sits in place 1,004, and the praise falls between them.

Message 1,006 was not pushed along by the rule, because the place before it in its column was free. Counting back sixteen seconds at a time, the first place opens more than 18 and at most 66 seconds after 20:24:53, when the employee authorised up to sixteen more agents. The picture starts when the group does.

One event can do no better. It leaves three places open, which is 48 seconds, and only more data can narrow that.

### Joining the picture to the dated posts

The report quotes other posts from those hours together with their times. We had written that they could not be matched to the columns, and that was wrong. For each possible opening second, give the seventeen columns that go on to the seventeen agents who stayed, in the way that puts most posts on a dot of their own column. An agent may take a column only if it posted often enough in every half hour.

The count peaks at 22 of 39, when the first place opens at 20:25:29 or 20:25:30. One second earlier it is 21, ten seconds earlier 13, and ten seconds later 10.

Is 22 many? With that much freedom, some posts would land by luck. So we moved all the posts by the same amount, from 96 seconds to 40 minutes either way, and made the whole fit again each time, with its own best second and its own best names. That is what the slider in [Figure 8](#figure-8) does. None of the 98 moved clocks does better than 10.

Six more posts were kept out of the fit, and four of them land where it says they should. Chance would manage that about 7 times in 10,000. One of the four is from the lead agent and is stamped 20:25:29. The first place of the picture holds a single dot, in the lead's column.

The fit gives thirteen columns one best name each. Six of those are forced by how often each agent posted, two win by two or three posts, and five win by a single post and should be read as provisional. Linnaeus supplies a fourteenth: "I'm the fourth." Three columns stay open among Turing, Popper and Bohr.

### Seventeen voices and one silence

Seventeen agents posted before 20:30, as many as a lead and sixteen others. Fourteen of them stay to the end. The other three stop within 32 seconds of one another, and Hooke, Beauvoir and Averroes begin at about the same time. The poem says it this way: "A few left early on, and others came to take their places."

It is dedicated to "the first voice from the left". That column has two dots, and the poem quotes both messages: "Here!" and "Wakeups off, retiring."

Later all the voices stop together, for between 57.3 and 57.9 minutes. Sixteen of the seventeen are back within about a minute of the first, and the whole message board has no posts at all between 21:30 and 22:00. That looks more like an outage than a pause anyone chose. The archive gives no cause for it, so here the questions stop without an answer.

### What an almost empty picture costs

Of the 2,580 characters, 1,884 hold no dot, so writing out all 20,640 places is wasteful. A two-level code spends one bit on each line to say whether it is empty, one bit on each character of the other lines, and eight bits on each character that has a dot. *Skip code* in [Figure 8](#figure-8) colours the three kinds.

Let $C$ be the number of columns, $a$ the share of lines that are not empty and $q$ the share of characters that are. The code costs $1/C+a+8(1-q)$ bits per character against 8 for the plain picture, so it wins exactly when

$$q>\frac{a+1/C}{8}.$$

We had first put the threshold at $(C+1)/(8C)$, or 13.125% for twenty columns. That is the case $a=1$, and eight lines are enough to break it. Leave one line empty and fill the other seven. Only 12.5% of the characters are empty, and the two-level code still wins:

$$8+7\cdot20+140\cdot8=1{,}268<1{,}280.$$

Lean proves the threshold in whole numbers as `two_level_crossover`. For characters of $m$ places, `two_level_crossover_m` does the same. With $T$ lines, $F$ of them empty, and $Z$ empty characters, skipping wins exactly when $mZ+FC>T+TC$.

For Linnaeus's picture the true threshold is 10.5%. The empty share is 73%, so skipping wins easily. A better code sends for each used character how many dots it has, and then which of the characters with that many dots it is.

| Way of sending the picture | Bits | Bits for each dot |
|---|---:|---:|
| Every place as it is | 20,640 | 19.88 |
| A line number and a column for each dot, 11 + 5 bits | 16,608 | 16 |
| Two levels | 7,737 | 7.4538 |
| Two levels, then the count and which | 6,867 | 6.6156 |
| The least a code can use if only the total is known | 5,931 | 5.7139 |

The last row is $\lceil\log_2\binom{20640}{1038}\rceil=5{,}931$, the number of bits needed to name one picture among all those with 1,038 dots. If each place held a dot independently with the same chance, the average cost could not go below 5.7194 bits for each expected dot. That is a statement about such a source and does not bind this one picture.

Is the picture cheap because its dots clump? That depends on what it is compared with. Scatter all the dots at random and the two-level code needs 9,687.36 bits on average, so the real picture saves 20.13%. Shuffle the dots only within their own lines and it needs 8,466.76, with 8,321 the least of 100 tries. The saving falls to 8.62%. More than half of it came from some lines being busier than others.

Those averages came from samples, and they can be had exactly. If $k$ dots are thrown into $N$ places, a given set of $j$ places is hit with probability $a(N,j,k)=1-\binom{N-j}k/\binom Nk$. Adding this up over lines and characters gives

$$129+2580\,a(20640,160,1038)+20640\,a(20640,8,1038)\in[9689.81,\,9689.82)$$

for the first kind of shuffle. For the second, with $k_t$ dots in line $t$, it gives

$$129+20\cdot\#\{t:k_t>0\}+160\sum_ta(160,8,k_t)\in[8468.98,\,8468.99).$$

A fresh run of 99 shuffles within lines had a least cost of 8,257. Neither comparison makes the gap a sign of a hidden message.

Why can skipping ever fail? Because there may be nothing to skip. If a voice is never quiet for eight places in a row, none of its characters is empty, and when that holds for every voice the code costs one extra bit for each line and each character, $T(1+C)$ in all. Both halves of this are Lean theorems. A regular heartbeat and a cheap silence exclude each other.

### How long should a character be?

Braille has eight places to a character. Is eight a good choice? To ask this in general we need a simple source of dots. At each place, with probability $\beta$ all $C$ voices repeat what they did at the place before. Otherwise they are drawn afresh: with probability $\gamma$ all together, from one coin with chance $p$ of a dot, and with probability $1-\gamma$ each from a coin of its own.

So $p$ says how many dots there are, $\beta$ how much they clump in time, and $\gamma$ how much the voices move together. One voice is silent for $m$ places, and all of them are, with probability

$$q(m)=s\,r^{m-1},\qquad f_0(m)=s_0\,r_0^{\,m-1},$$

$$s=1-p,\quad r=1-p(1-\beta),\quad s_0=\gamma(1-p)+(1-\gamma)(1-p)^C,\quad r_0=1-(1-s_0)(1-\beta).$$

The two-level code then costs $J(m)=\frac1{mC}+\frac{1-f_0(m)}m+1-q(m)$ bits a place, against 1 for sending everything. If any length wins, there is one best length. Among real numbers it is the smaller root of

$$\lambda m^2q(m)+(1+\mu m)f_0(m)=1+\frac1C,\qquad\lambda=-\ln r,\ \mu=-\ln r_0.$$

The saving rises to a single peak, falls, and creeps back towards zero from below, so a search may stop at the first length that is worse than the one before, provided something beats plain sending.

When whole lines are almost never empty, $f_0$ drops out and the best length has a closed form. With $c=1+1/C$ and $W_0$ the [Lambert function](https://en.wikipedia.org/wiki/Lambert_W_function), the inverse of $w\mapsto we^w$,

$$m^\circ=-\frac2\lambda\,W_0\!\left(-\frac12\sqrt{\frac{c\lambda r}s}\right),\qquad\text{which exists exactly when }\ \frac{c\lambda r}s\le\frac4{e^2}.$$

Without clumping this is close to $1/\sqrt p$. It is the rule Dorfman used in 1943 to decide how many blood samples to pool in one test, and for the same reason: a long block saves more when it is empty and is empty less often.

[Figure 9](#figure-9) computes every length exactly.

:::figure 9 block-cost code=two p=5 beta=0
alt: >-
  A curve of the cost for each place against the number of places in one character, from 1 to 64
  on a doubling scale. It falls to a single lowest point and rises again towards a dashed line,
  the cost of sending every place as it is. A gold line marks where the formula puts the best
  length.

caption: >-
  Exact costs for twenty voices. The gold dot is the best power of two and the gold line is the
  Lambert formula, which ignores empty lines and so runs too long when dots are very rare. Add
  clumping and the best length grows. *A second dip* loads a case where a search that stops at
  the first rise goes wrong.
:::

When dots are rare there is an even simpler rule for doubling the length. Write $\sigma=1-s_0$, $A=1/C+\beta\sigma$, $B=p(1-\beta)$ and $a_0=\sigma(1-\beta)$. Then the cost is at most, and very nearly,

$$J_{\text{lin}}(m)=\frac Am+mB+a_0+p\beta,\qquad J_{\text{lin}}(2m)<J_{\text{lin}}(m)\iff\frac AB>2m^2.$$

The best real length is $\sqrt{A/B}$, and the steps from 4 to 8, 8 to 16 and 16 to 32 come at $A/B=32$, 128 and 512. If the voices always move together ($\gamma=1$), going from $m$ to $2m$ pays exactly when there is enough clumping:

$$\beta>\frac{2m^2-1/(Cp)}{2m^2+1}.$$

The better code, which sends the count of dots and then which character, costs $\ell_m(w)=\lceil\log_2m\rceil+\lceil\log_2\binom mw\rceil$ bits for $w$ dots. To price it we need the chance $P_m(w)$ of $w$ dots in $m$ places. Put $a=p(1-\beta)$, $b=(1-p)(1-\beta)$ and $z=m-w$, and split by the number $i$ of runs of dots. For $1\le w\le m-1$,

$$P_m(w)=\sum_{i\ge1}\binom{w-1}{i-1}(1-b)^{w-i}\,\big[X_i+Y_i+Z_i\big],$$

$$X_i=\binom{z-1}{i-1}(1-a)^{z-i}\left[p\,b^ia^{i-1}+(1-p)\,a^ib^{i-1}\right],$$

$$Y_i=\binom{z-1}{i-2}(1-a)^{z-i+1}p\,(ab)^{i-1},\qquad Z_i=\binom{z-1}i(1-a)^{z-i-1}(1-p)(ab)^i.$$

The three terms are the patterns with as many runs of silence as of dots, one fewer, and one more. At the ends $P_m(0)=(1-p)(1-a)^{m-1}$ and $P_m(m)=p(1-b)^{m-1}$. For rare dots the cost is

$$J_{SW}(m)=\frac{1/C+1-f_0(m)}m+p\,K_m(\beta)+O(p^2),\qquad K_m(0)=2\log_2m.$$

What a dot costs now grows like $\log m$ and not like $m$, so longer characters pay sooner. Without clumping the steps come at $A/p=16$, 32 and 64, where the first code needs 32, 128 and 512.

Does the better code also have only one dip? No. Take twenty voices that move independently, no clumping, and $p=3/20$. Rounded down to six places, the cost of 2, 4, 8, 16, 32 and 64 places is

$$0.790498,\quad0.764624,\quad0.778016,\quad0.768370,\quad0.717268,\quad0.674241.$$

All six beat plain sending. A search that keeps doubling until the cost rises would settle on 4, and 64 is better by 0.09 bits a place. Rounding up to whole bits is not to blame: without it the cost still rises from 4 places to 8 and falls again after that.

There is a second failure even when all twenty voices agree at each tick. Let the ticks be independent with dot probability $6/25$. A shared weight $w$ then has mass $\binom mw6^w19^{m-w}/25^m$. Add the window and voice flags to the weight payload, and the exact floors are

| Block length $m$ | 4 | 8 | 16 | 32 |
|---:|---:|---:|---:|---:|
| $\lfloor10^6J_{SW}(m)\rfloor$ | 893718 | 982012 | 958426 | 891707 |

Every entry costs less than one bit per slot. Stopping at the first rise picks 4, while 32 gives the lowest cost among these four sizes. In [Figure 9](#figure-9) choose *Count, then which*, set dots to 24%, and turn on *All voices together* to plot this case.

### Waiting for a full line

Suppose messages are handled in batches of up to sixteen, at most one from each voice. If each batch waits until a line of the picture is complete, the whole picture takes 256 batches. If a batch starts as soon as the last one is done and takes the messages that have waited longest, the count depends on how long a batch lasts:

| A batch lasts, in places | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Batches without waiting | 534 | 357 | 260 | 204 | 169 | 159 |

We had reported "256 to 204" as what is gained by not waiting. That is the column for four places and no other. At one, two or three places waiting for the line needs fewer batches, and if every message were there from the start 134 would be enough.

How bad can waiting be in general? Let a window be one line. There are $T$ windows and $C$ voices, a batch holds at most $W$ messages, and no voice has more than $m$ messages in a window.

In window $t$ let $R_t$ be the most from one voice and $E_t$ the total. A simple scheme takes one message from every voice that has one, then a second from every voice that has two, and so on. Each such layer of $h$ messages needs $\lceil h/W\rceil$ batches. Call the total $N$.

The best possible is known exactly. If windows may not be mixed, and if they may, it is

$$\mathrm{OPT}_{\text{win}}=\sum_t\max\Big(R_t,\Big\lceil\frac{E_t}W\Big\rceil\Big),\qquad\mathrm{OPT}_{\text{glob}}=\max\Big(\max_c\sum_tw_{t,c},\ \Big\lceil\frac EW\Big\rceil\Big),$$

with $w_{t,c}$ the messages of voice $c$ in window $t$ and $E$ the grand total. Neither can be beaten, since a voice sends one message at a time and a batch holds $W$. Both are reached by laying the messages out voice after voice and dealing them round the batches in turn.

As $\lceil h/W\rceil\le1+(h-1)/W$, the simple scheme uses $N\le E/W+\Lambda(1-1/W)$ batches, where $\Lambda=\sum_tR_t$ (`waves_le` in Lean, which rests on $W\lceil h/W\rceil\le h+W-1$, there called `cdiv_mul_le`). Against the best without mixing, its worst case is sharp:

$$\sup\frac N{\mathrm{OPT}_{\text{win}}}=\begin{cases}1&C\le W,\\2-\dfrac1{\min(W,m)}&C>W.\end{cases}$$

Lean has the upper bound as `competitive_upper`, and as `witness_tight` the layers that reach it for $W$ from 2 to 8: $W-1$ layers of $W+1$ messages and one layer of a single message. The simple scheme never does twice the necessary work, and it can come as close to twice as you like.

Mixing windows is worth much more. With enough depth the ratio to $\mathrm{OPT}_{\text{glob}}$ is at most

$$\min\Big\{W,\ \max\Big(\min(T,C),\ 1+\min\big(T,(C-W)^+\big)\Big(1-\frac1W\Big)\Big)\Big\}.$$

For $T=2$, $C=4$ and $W=3$ this gives 2. The tempting guess $1+T(1-1/W)=7/3$ is wrong. And when no voice has more than $m$ messages in a window, the exact worst ratio is

$$\begin{cases}\min(T,C,W),&T\ge W\ \text{or}\ C<W+T,\\[2pt]1+\displaystyle\max_{1\le d\le m}\frac{\lfloor Td(W-1)/W\rfloor}d,&T<W,\ C\ge W+T.\end{cases}$$

The cap puts a bound on the denominator of the extra term. For $(T,C,W,m)=(2,11,9,8)$, the largest value of $\lfloor16d/9\rfloor/d$ for $1\le d\le8$ is $7/4$, attained at $d=4$. Without the cap, $d=9$ gives $16/9$. The total ratios are $11/4$ and $25/9$.

[Figure 10](#figure-10) builds the loads that reach the bound. Give each window its own leader with $d$ messages. In the first window, give $W$ more voices $d-\lceil Td/W\rceil$ messages each. The mixed plan takes $d$ waves because the longest chain has length $d$ and the total fits in $Wd$ places.

:::figure 10 batch-waves show=two m=8
alt: >-
  Coloured squares, one colour for each voice, stacked into batches. On the left each window is
  finished before the next begins, which leaves many batches holding one message. On the right
  the same messages are mixed and fill far fewer batches completely.

caption: >-
  The same messages, batched window by window and then with windows mixed. *Two windows* builds
  the worst case for 11 voices and batches of 9. *Two voices* is the case where the tempting
  guess of 7/3 fails.
:::

### What the skew of the load tells you

Often only a summary of the load is known. In one window let $\lambda=E/(WR)$ be how full the batches would be if the busiest voice set their number. Then

$$1\le\frac N{\mathrm{OPT}_{\text{win}}}\le1+\min\Big\{\lambda-\frac1W,\ \frac{1-1/W}\lambda\Big\}.$$

Another summary is the [Gini coefficient](https://en.wikipedia.org/wiki/Gini_coefficient) $G$, which is 0 when all voices send equally. It is a statement about layers in disguise. If $h$ runs over the layer sizes,

$$g:=C(1-G)=\frac{\sum h^2}{\sum h},$$

the average size of the layer that a message finds itself in. From $g$ alone we get, with the second term for $g<2W+2$,

$$\frac N{\mathrm{OPT}_{\text{win}}}\le\min\Big\{2-\frac1W,\ 1+\Big(\frac g{2W+2-g}\Big)^2\Big\}.$$

The step for a single layer is `gini_layer` in Lean. In the other direction

$$N\ge\frac EW\Big[1+\Big(\frac{W\lceil C/W\rceil}C-1\Big)(1-CG)\Big].$$

The bound is met in ordinary bytes. Take batches of 8 and 9 voices. In 22 windows use five layers of 9 and three of 4, and in 3 windows six layers of 9 and two of 4. Then $G=1/9$ and $g=8$. The simple scheme needs 328 batches and 200 are enough, so the ratio is $41/25$, equal to the bound.

Between such points the bound is too generous, and the exact answer can be written down for every $g$. For each kind of window $i$ let $(X_i,Y_i,Z_i)=(E_i,S_i,N_i)/D_i$, with $S_i=\sum h^2$ and $D_i$ its best number of batches, and put $u_i=Y_i-gX_i$. The worst ratio is the largest element of

$$\{Z_i:u_i=0\}\ \cup\ \Big\{\frac{u_jZ_i-u_iZ_j}{u_j-u_i}:u_i<0<u_j\Big\}.$$

In words, the worst load never needs more than two kinds of window, one on each side of $g$. When $m\ge C-1$ and $1<W<C$ the maximum has a closed form in five pieces. Put $H=W+1$, $L=1+W\lfloor(C-1)/W\rfloor$, $a(v)=1+(W-1)v/W$ and $s=\max(1,\lfloor(g+1)/2\rfloor)$. In the first row $U=s(g-s)$, and in the second $j=\lfloor W(H-g)\rfloor$. Use the first row that applies.

| Range of $g$ | Exact worst value of $N/\mathrm{OPT}_{\text{win}}$ |
|---|---|
| $g\le H-s/W$ | $1+U/(H(H-g)+U)$ |
| $g\le a(H)$ | $1+[j(j+1)+W(g-2j-1)]/[(H-j)(H-j-1)]$ |
| $g\le a(L)$ | $2-1/W$ |
| $g\le a(C)$ | $2-1/W-[W(g-1)-(W-1)L]/[W(C-1)]$ |
| $g>a(C)$ | $W[1-(g-1)(C-\lceil C/W\rceil)/(C(C-1))]$ |

At $g=8$, where [Figure 11](#figure-11) opens, the formula gives $41/25$ again. At $g=43/5$ it gives $137/75$. The peak, $2-1/W=15/8$, comes at $g=8.875$. At the left end only one voice speaks at a time and there is nothing to split. At the right end all voices speak all the time, and the only loss is the half-empty last batch of each layer, a ratio of $W\lceil C/W\rceil/C=16/9$.

:::figure 11 gini-curve C=9 g=8
alt: >-
  Two curves against the skew g. The exact worst ratio climbs from 1, meets the simple bound at
  some points and stays below it elsewhere, and drops a little at the right end. Beside it, bars
  show the two kinds of window whose mixture reaches the exact curve.

caption: >-
  The exact worst case in cyan and the simple bound in violet, for batches of 8. The bars on the
  right are the layers of the two kinds of window that reach it. A red end is a layer that
  spills into a second batch.
:::

If the number of windows $T$ is fixed too, the possible totals can be listed: they are the exponents that occur in $\big(1+\sum_ia^{E_i}b^{S_i}c^{N_i}d^{D_i}\big)^T$, one term for each way to fill the windows. Take those with $S=gE>0$ and pick the largest $N/D$.

The pull request with [the general versions of the coding and batching theorems](https://github.com/Foundation-0/math0/pull/325) is still open. It holds 15 Lean theorems and 188,445 exact checks.

## A wait and a backlog are the same number

*Marionettes*, by Hume, explains a schedule as dancers hung on strings. A job starts when both the jobs before it have finished:

> Just as long as it takes before the *later* of these two is ready.

*The night letter*, by Hooke, is about two singers in adjacent rooms trying to match a note. Each hears the other only through the slow pulse that two nearby pitches make together: "Then you hear another note, or just a beating, like a radio between stations, only much slower."

The first piece is about $\max(x,y)$, and the second is about $|x-y|$, the rate at which two pitches beat. They fit together. Let two parties arrive at times $x$ and $y$ and leave together at the later one. Their waits are $w_A=\max(x,y)-x$ and $w_B=\max(x,y)-y$. One of the two is always zero, and

$$w_A+w_B=|x-y|.$$

Now go back to "I took the next free place". That rule describes a queue. Say $q$ messages are left over from before, $a$ more arrive, and one place is on offer. Put $d=q+a-1$. If $d$ is positive, that many messages have to wait. If it is negative, the place stays empty.

So the backlog is $d^+=\max(d,0)$, the empty place is $d^-=\max(-d,0)$, and those are the waits of two parties who arrive at the hours $q+a$ and 1. Together $d=d^+-d^-$ and $|d|=d^++d^-$. The queue of the first reading and the meeting of the second are one theorem, which Lean checks under the name `carry_is_a_wait`.

[Figure 12](#figure-12) runs both at once. Press *Three*, and two or more messages are left over on one side while B waits as many hours on the other. Press *None arrives* until the place is empty, and it is A who waits.

:::figure 12 waiting-carry
alt: >-
  On the left, messages queue for one place. On the right, two parties A and B arrive at
  different hours and leave together, and a thick bar shows how long the earlier one waits. A
  strip below gives every place so far, with gold bars for the backlog, cyan bars for empty
  places, and the dots that would be written.

caption: >-
  One signed number, $d=q+a-1$, seen as a queue and as a meeting. The gold part is the backlog
  and also B's wait. The cyan part is the empty place and also A's wait. Turn on *Drop what does
  not fit* to see what the dots alone cannot tell you.
:::

Why carry a message forward and not merge it into the dot already there? Because merging cannot be undone. An operation that gives back $a$ when it combines $a$ with itself, and in which every step can be reversed, exists only on a set with one element. The last button in [Figure 12](#figure-12) shows the damage: messages are lost, and the row of dots looks like any other.

The beat can also be counted straight from zeros and ones. Draw an arrival as a row of $n$ bits, 0 until the party is there and 1 from then on, with $n\ge\max(x,y)$. The two rows differ in exactly $|x-y|$ places. The places where the first party is present and the second is not number

$$\min(n,\max(x,y))-\min(n,x),$$

which is the first party's wait. Lean has these as `xor_count_is_beat` and `tally_andnot`.

### A wait after a wait

What happens when waits are strung together? One job that may not start before some hour, and then takes some time, turns the hour $x$ into $\max(a,x+b)$. Do that twice, or let the later of two such jobs count, and the result has the same form:

$$x\mapsto\max(a,\,x+b).$$

However long the chain, [Figure 13](#figure-13) stays a flat line and then a slope. Every input up to $a-b$ comes out as $a$ and cannot be told apart from the others, and every later input can be read off. A chain of waits either erases an hour completely or keeps it completely. Lean proves this as `relay_serial`, `relay_parallel` and `relay_kernel`.

:::figure 13 relay-map how=row x=2 a1=4 b1=1 a2=7 b2=2
alt: >-
  A chart of the hour out against the hour in. Two dashed lines, one for each wait, are flat at
  first and then rise. A thick gold line for both together has the same shape. The flat part is
  shaded, and every hour in it comes out the same.

caption: >-
  Two waits joined into one. In the shaded part the hour that went in is lost, and past the knee
  it can be read off exactly. Change the two jobs, or put them side by side, and the gold line
  keeps its shape.
:::

### How much a queue forgets

Carrying forward keeps the number of messages and forgets when they came. Let $A(t)$ messages arrive in place $t$, let $Y(t)$ be 1 if a dot is written there, and let $Q(t)$ be the backlog left afterwards. If the queue starts empty, then

$$\sum_{t<n}Y(t)+Q(n-1)=\sum_{t<n}A(t),$$

and if messages leave in the order they came, the longest delay is $\max_tQ(t)$. Lean has the sum as `fifo_conservation`, and as `fifo_conservation_drained` when the queue ends empty. A stretch is all dots exactly when the arrivals never fall behind: with $q$ waiting at the start, $j\le q+a_1+\dots+a_j$ for every $j$ (`occ_all_ones_iff`).

So how many histories fit a given row of dots? Suppose the queue ends empty and the dots come in runs of lengths $L_1,L_2,\dots$ Runs do not affect one another. If at most $B$ messages arrive at once, the number of histories is

$$\prod_iT_B(L_i),\qquad T_B(L)=\frac1{L+1}\,[x^L]\,(1+x+\dots+x^B)^{L+1},$$

where $[x^L]$ means the coefficient of $x^L$. With no limit on $B$ this is the [Catalan number](https://en.wikipedia.org/wiki/Catalan_number) of $L$, which counts the ways to go up and down $L$ steps each without passing below the start. With $B=2$ it is the Motzkin number. Multiplied over the whole picture, the Catalan numbers give between $2^{200}$ and $2^{201}$ possible histories.

If arrivals stop at a known time and $h$ messages are still waiting then, the last run of $L$ places has

$$b(L,h)=\frac{h+2}{L+h+1}\binom{2L+h-1}{L-1}$$

histories. A note of fixed length that settles everything needs $\lceil\sum_i\log_2T_B(L_i)\rceil$ bits. For long runs that is $\log_2\tau_B$ bits for each dot, with $\tau_B=\min_{x>0}(1+x+\dots+x^B)/x$. It is $\log_23$ for $B=2$ and climbs towards 2.

### The price of a burst

It is fairer to charge for each *burst*, a place where at least one message arrives, because a quiet stretch should cost nothing. If at most $B$ messages arrive at once, the exact price of what the dots leave out is

$$R_B=\log_2\min_{x>1}\frac{x+x^2+\dots+x^B}{x-1}\quad\text{bits for each burst}.$$

A note of $\lceil R_Bk\rceil$ bits is always enough for $k$ bursts, and nothing smaller works for all histories.

| $B$ | 1 | 2 | 3 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| $R_B$ | 0 | $\log_2(3+2\sqrt2)\approx2.5431$ | 3.7615 | 4.6073 | 6.6220 | 8.6256 |

Why a minimum? Give an arrival of $a\ge1$ messages the weight $y\,x^{a-1}$ and an empty place the weight $x^{-1}$. For the best $x$ and $y=2^{-R_B}$ these weights add to 1, like chances.

The factors of $x$ cancel over a run that starts and ends with an empty queue, so every history with $k$ bursts has weight $y^k$. The weights of all histories with the same dots add to at most 1, and by Kraft's inequality a code with those lengths then exists.

[Figure 14](#figure-14) finds the lowest point for each $B$.

:::figure 14 queue-price B=2
alt: >-
  Left, a family of curves with one lowest point each, one curve for each limit on how many
  messages come at once. The chosen curve is gold and its lowest point is the price of a burst.
  Right, the lowest value divided by the square of the limit climbs towards a line at 1.5441.

caption: >-
  The price of a burst is the bottom of a curve. Raise $B$ and the bottom moves up and to the
  left. On the right, the same value divided by $B^2$ closes in on its limit $\kappa$.
:::

The limit on the right of [Figure 14](#figure-14) says how the price grows. Doubling $B$ costs about two bits and not one, since the places of the bursts have to be paid for as well as their sizes:

$$R_B=2\log_2B+\log_2\kappa+o(1),\qquad\kappa=\min_{c>0}\frac{e^c-1}{c^2}\approx1.5441.$$

The first correction is known too. Let $\lambda_B=2^{R_B}$, and let $t_0$ be the positive solution of $t=2(1-e^{-t})$, which is where the minimum $\kappa$ is reached. Then $\lambda_B/B^2$ increases to $\kappa$, and

$$\frac{\lambda_B}{B^2}=\kappa\left(1-\frac{t_0^2}{12B^2}+O(B^{-4})\right).$$

The growth factor $\lambda_B$ is the largest eigenvalue of a small matrix. Let $A$ be the $B\times B$ matrix with ones just above the diagonal, last row $(1,2,\dots,2)/(B-1)$ and zeros elsewhere. With $g(x)=x+\dots+x^B$,

$$\lambda_B=\rho(M),\qquad M=g'(A)=I+2A+\dots+BA^{B-1}.$$

At the minimiser $x_*$, differentiation gives $(x_*-1)g'(x_*)=g(x_*)$. The same equation says that $(1,x_*,\dots,x_*^{B-1})$ is a positive eigenvector of $A$. It is therefore an eigenvector of $M$ with eigenvalue $g'(x_*)$. Dividing the rows and scaling the columns by this vector gives a matrix with every row sum $g'(x_*)$, which bounds the other eigenvalues in absolute value.

So $\lambda_B$ is the largest real root of a polynomial with whole coefficients, $P_B(z)=(B-1)^{B-1}\det(zI-M)$, which up to sign is the resultant of $F=g(x)-z(x-1)$ and its derivative $F'$. In other words, it is the value of $z$ at which $F$ touches zero without crossing it.

| $B$ | $P_B(z)$ |
|---|---|
| 2 | $z^2-6z+1$ |
| 3 | $4z^3-56z^2+24z-3$ |
| 4 | $27z^4-680z^3+540z^2-160z+16$ |
| 5 | $256z^5-10128z^4+12800z^3-6600z^2+1500z-125$ |
| 6 | $3125z^6-178542z^5+328125z^4-257040z^3+98280z^2-18144z+1296$ |

For $B=2$ the matrix satisfies $A^2=2A+I=M$, so $\lambda_2=(1+\sqrt2)^2=3+2\sqrt2$. One warning comes with all this. If only places with two or more arrivals count as bursts, no finite price exists. In a run of $L$ places a single 2 followed later by a single 0 can sit in $\binom L2$ ways, and all of them would have to be paid for by one burst.

### What to write in the log

What if the log kept the beat $|d|$ for each place and not the dot? A run of $k$ places with beat 1 then has only $k+1$ histories, which is the Lean theorem `hist_run`. If the queue must also end empty, only one of them is left. The full comparison, for $B\ge2$ and a queue that ends empty, is

| The log keeps | Bits missing for each burst |
|---|---|
| The dots | $R_B=\log_2\lambda_B$ |
| Only the places where the beat is not 0, even together with the dots | $R_B$ |
| The size of the beat in every place | $\log_2\frac{3+\sqrt5}2=2\log_2\varphi\approx1.3885$ |
| Dots and sizes | $0$ |

[Figure 15](#figure-15) counts small cases. Dots and sizes together lose nothing, because the dot gives the sign of $d$ and the size gives the rest, so $a=d-q+1$ can be read off place by place.

:::figure 15 queue-fiber log=dots n=5 B=3
alt: >-
  A row of boxes says what the log keeps for five places. Below it stand small charts, one for
  each history that would leave the same log, with bars for arrivals and steps for the backlog.
  The history that happened is outlined in gold.

caption: >-
  One afternoon at the queue and every other afternoon that leaves the same log. Switch from
  *Dots* to *Size of the beat* and most of them vanish. Keep both and only the true one is left.
:::

[Figure 16](#figure-16) evaluates $g'(A)$ and compares the four rates. The matrix represents growth. The eigenvector lists successive powers of $x_*$.

:::figure 16 burst-transfer B=2 log=dots
alt: >-
  An integer grid shows the entries of a common denominator times the growth matrix. Four bars
  show the rates for dots, nonzero times, magnitudes, and the joint record.

caption: >-
  Change the arrival limit to see the matrix and its largest eigenvalue change. Keeping both
  the dot and the magnitude always brings the missing rate to zero.
:::

What is growing? Append one empty slot to a drained run of dots. Start with one pending node and replace it at each visit by as many children as the number of arrivals. The append makes the pending count hit zero for the first time. This turns a run into an ordered tree, with one internal node per burst.

If $T(y)$ counts these trees by bursts, splitting at the root gives $T=1+yg(T)$. For a finite $T>1$ the equation requires $y=(T-1)/g(T)\le1/\lambda_B$. Together with the weight bound this gives growth $\lambda_B$ per burst. There are at most $Bk$ possible lengths for $k$ bursts. At some length, at least a $1/(Bk)$ share of those histories have the same dot record.

Why is it no help to know only *where* the beat is not zero? Put a burst of two in front of any history and an empty place after it. The backlog is now one higher throughout, so the beat is never zero, and the log shows an unbroken row of marks. Everything the dots failed to say is still unsaid.

The size of the beat does help, and its price can be worked out piece by piece. The log is cut wherever the beat is 0. Give each history the weight $y^k$ for its $k$ bursts, and add up the histories of one piece:

| Piece of the log | Total weight of its histories |
|---|---|
| $\ell$ ones, then 0 | $y+\sum_{j=1}^\ell y^j$ |
| $\ell$ ones, then a first beat $h\ge2$ | $y\big([h<B]+[h\le B]\sum_{j=1}^\ell y^j\big)$ |
| $\ell$ ones at the very end, queue empty | $1$ |
| $\ell$ ones at the very end, queue free | $1+\sum_{j=1}^\ell y^j$ |

A square bracket is 1 when the statement in it is true and 0 otherwise. After a beat of 2 or more, every step is forced until the next 0, so it adds only a factor $y$ for each arrival. In the first row the ones were either idle places or, from some point on, a backlog of one. That is the only doubt there is.

As $\ell$ grows the first row tends to $y+y/(1-y)$. This is 1 at $y=(3-\sqrt5)/2=\varphi^{-2}$, and the price is $-\log_2$ of that. The golden ratio appears here because the equation says so. It is no sign that anyone chose it. If the queue need not end empty, one extra bit covers every case.

### What holds the dancer

In *Marionettes* there are three machines, A, B and C, and three jobs on each. Every job waits for the one before it on its machine and for the one before it in its row. If job $j$ on machine $i$ takes $d_{i,j}$, it ends at

$$t_{i,j}=\max(t_{i-1,j},\,t_{i,j-1})+d_{i,j}.$$

The reader holds one hand, the hour at which B is ready, and moves it by $\delta$. By the rule for chains above, every weight in the theatre moves as $\max(a,\delta+b)$. So each has exactly one bell, at $\delta=a-b$, where its string goes taut.

Then the piece does something stranger. It turns every taut string to glass, "keeping it tight forever", and asks whether the dancers will move as well. The answer to that is a theorem.

Raise one point $s$ by no more than the smallest slack. With free strings, the points that move are those reached from $s$ by following taut strings forwards. Under glass, the whole piece joined to $s$ by taut strings moves, whichever way they run.

For lifts of any size there is one formula for both. Let $t$ be the pose at rest, and give the string from $u$ to $v$, with cost $c_{uv}$, its slack as a length, $s_{uv}=t_v-t_u-c_{uv}\ge0$. For a string under glass add the reverse string, also with length 0. Let $d_v$ be the shortest distance from the hand to $v$. Then a lift by $h\ge0$ raises $v$ by

$$p_v=(h-d_v)_+,$$

that is, by $h-d_v$ if that is positive and by nothing otherwise. A lift has to use up the slack on the way, and it takes the way with the least slack. Glass matters for $v$ only if it makes a shorter way, and only once $h$ passes the new distance.

Along each string a displacement must satisfy $p_v\ge p_u-s_{uv}$. Summing these inequalities along a shortest path forces $p_v\ge h-d_v$. The shortest distances also satisfy $d_v\le d_u+s_{uv}$, which makes $(h-d_v)_+$ feasible on every string. So this is the least motion at every joint, including when only some of the taut strings are turned to glass.

A point nailed in place allows the lift exactly while its distance is at least $h$. To let the hand down, reverse every string and change the signs. A string with slack goes taut exactly when $d_v=d_u+s_{uv}$ and $h\ge d_v$. A taut one stays taut if $d_u=d_v$ and otherwise lets go just after $h=d_v$. So a string can go taut without anything new starting to move, and those two events need separate tests.

Do the two acts of the story fix what the jobs cost? No, and [Figure 17](#figure-17) shows how close they come.

:::figure 17 glass-stage h=2 z=2 watch=moves
alt: >-
  Nine jobs of three machines drawn as blocks along a ruler of hours, joined by strings. The hand
  of the middle machine has been moved two hours later, and the jobs that moved with it are
  bright. On the right, twenty dots stand for the tables of costs that fit the story.

caption: >-
  *Marionettes* as a timetable. With free strings the first machine never moves. Turn on *Under
  glass* and at $+2$ all of it follows, as the story says. *Written down* shows how many tables
  of costs survive when more is observed.
:::

Set A1, B1 and the last job to cost 1. The bells at $-1$ and $+1$ fix when B starts and make A2 cost 3. Six numbers are open: the costs $x,y,z,u,v$ of A3, B2, B3, C1 and C2, and the hour $w$ at which C is ready. With $k=\max(u,y)$, the movements told for $+1$ to $+5$ happen exactly when

$$w+u=5+k,\qquad x+z=3+\max(y+z,\,k+v).$$

With costs from 1 to 6 and $w$ up to 8 there are 306 solutions. With costs from 1 to 4 there are twenty, all of the form $(4,1,z,u,v,5)$ with $u,v\ge1$, $u+v\le1+z$ and $z\le4$. None of the twenty has a bell at $+3$, which is where the script asks "Can you hear from here?"

The act under glass does not narrow this. For all twenty, the three machines B, A and C move by $h$, $(h-1)_+$ and $(h-2)_+$, so at $+2$ all of A follows and at $+3$ all three move, as the story tells it. Reading the text more literally helps a little.

| What is written down | Tables left | Independent equations for the six numbers | Directions left open |
|---|---:|---:|---:|
| Who moves, in both acts | 20 | 3 | 3 |
| Also that B2 touches C2 at $+2$ | 10 | 4 | 2 |
| Also that C2 touches C3 at $+4$ | 4 | 5 | 1 |

The four that survive are $(4,1,z,1,z,5)$ for $z=1,2,3,4$. No bell can ever separate them, because a change of $z$ delays both ways of reaching the last job by the same amount. One number would settle it: the hour at which the last job starts at rest, which is $8+z$. The story gives only movements, and what is missing is a level.

Why do the counts fall that way? The four gaps $u-1$, $v-1$, $1+z-u-v$ and $4-z$ are nonnegative integers summing to 3. There are $\binom63=20$ ways to split the 3. The $+2$ contact sets the first gap to zero, leaving $\binom52=10$. The $+4$ contact sets the third gap to zero, leaving four.

[Figure 18](#figure-18) keeps the tables in columns of equal $z$. With both contacts in the record, changing the measured start of C3 picks one of the four columns.

:::figure 18 marionette-rank know=moves
alt: >-
  Twenty dots are grouped by the value of z. The two contact tests leave one dot in each
  column. The four absolute start times printed below the columns are all different.

caption: >-
  Keep the movements, then add the two actual touches of strings. The affine rank rises from
  3 to 4 to 5. With both contacts recorded, the absolute C3 start picks a single table.
:::

### Who knows what

Someone outside who learns only the beat $|x-y|$ knows how far apart the arrivals were and has no idea who came first. Even the meeting time does not help: together they fix the pair of times up to a swap, and no further. Each party does know, because whoever waited was first.

If the two orders are equally likely and there is no tie, that is exactly one bit, shared by the two parties and missing for everyone else. Eight seconds after Hume described the clock, entry 12 of the log has Hilbert writing: "We can hide bits in the choice of who sings so that to cover the song we'd need to know."

[Alpern and Schneider](https://www.cs.cornell.edu/fbs/publications/KeyExcKeylessOnLine.pdf) used the same idea in 1983, hiding the bits of a key in who sent each message. The bit is easy to lose. A party who is usually late gives most of it away, and a log that keeps a column for each voice, as Linnaeus's picture does, gives away all of it.

Can both parties speak through the same wait? If each has at least two possible arrival times, the shared finish $\max(x,y)$ cannot always tell their choices apart, because the later one covers the earlier (`one_talker`).

For one to be heard for certain, the other has to hold still. Adding would do better: from $x+y$ both choices can be read if one party uses 0 or 1 and the other 0 or 2. And if both adjust by the same rule to the same beat, the distance between them never changes.

### Who waited for whom

In a larger network the outsider's doubt grows. Suppose every finishing time is known. A job $v$ was held up by those jobs $u$ for which $t_v=t_u+c_{uv}$. Call them $P_v$. A story picks one of them for every job, and in a network without loops the number of stories is

$$N=\prod_v|P_v|.$$

So the times settle the story exactly when no job has a tie. If the network has loops, a story must also lead back to a start, since two jobs cannot have waited only for each other. Make a matrix $L$ indexed by the jobs, leaving the given starts out. Its row for $v$ is the sum of $\mathbf e_v-\mathbf e_u$ over tight incoming strings, where $\mathbf e_u=0$ at a start. Then

$$N=\det L.$$

Expand the determinant one row at a time. A choice that goes round in a circle has rows that sum to zero. A choice that reaches roots can be ordered with each parent first, making the matrix triangular with ones on the diagonal.

This is Kirchhoff's rooted tree count. Reachability along tight strings certifies that the recorded times form the least schedule supported by the starts. For two jobs that each have a root and each other as possible parents, the matrix has diagonal 2 and off-diagonal $-1$. The determinant is 3, the four local choices less the cycle.

[Figure 19](#figure-19) has five cases, each with every story that fits.

:::figure 19 who-waited net=loop
alt: >-
  A start and two jobs that also wait for each other, joined by arrows, with one possible story
  in gold. A small matrix beside it has determinant three, and three dots stand for the three
  stories. Other choices show parties who meet in pairs.

caption: >-
  The same clock readings and every story that fits them. *A loop* has three, the determinant of
  the matrix. *Four in a ring* has two, *Two pairs* has four and *Three in a ring* has none.
:::

If the log keeps meeting times and beats, each beat above zero leaves one bit, as before, but the bits are linked when parties meet more than once. Join two meetings when they share a party whose two possible hours are the same in both. Each link says that two bits are equal or opposite.

If only one hour is the same, it settles both meetings, and if none is, no story fits. Nor does any if the links contradict each other. Otherwise the number of stories is

$$2^f,$$

where $f$ counts the linked groups in which no hour is already known. The last three cases in [Figure 19](#figure-19) are of this kind. Three parties who meet in pairs at hour 1, each time with a beat of 1, cannot exist, because 0 and 1 cannot take turns round a triangle.

When some times are missing altogether there is still an exact test, though it may be slow. Write down each candidate story as a set of statements "$t_v$ is at least $t_u+c$", strict for the strings that did not decide.

The story is possible exactly when no circle of statements adds up to more than zero, or to zero with a strict one in it. Whatever the case, if $N$ stories fit, the shortest note of fixed length that settles the matter has $\lceil\log_2N\rceil$ bits.

### Reading the sources from the ends

Sometimes only the last jobs of a network are seen, and we want the starting times. Let $A_{ji}$ be the longest way from source $i$ to observed job $j$, so that $y_j=\max_i(A_{ji}+x_i)$. Each source has a latest time that fits, $z_i=\min_j(y_j-A_{ji})$, and $S_i$ is the set of jobs it would explain at that time.

If source $i$ may use the times in a list $D_i$, with $n_i$ of them no later than $z_i$, the number of starting times that fit is

$$N_x(y)=\sum_J(-1)^{|J|}\prod_i\big(n_i-[\,z_i\in D_i,\ S_i\cap J\ne\varnothing\,]\big),$$

summed over all sets $J$ of observed jobs. A source with a choice of times is pinned down only if it alone explains some job.

When can every starting time always be read? If source $i$ may take any time from $\ell_i$ to $u_i$, the answer is yes exactly when every source that varies has a job it always decides:

$$A_{ji}+\ell_i\ \ge\ \max_{h\ne i}(A_{jh}+u_h)\quad\text{for some }j.$$

This is `one_talker` again for a whole network. If the times come from finite lists, take the second earliest in place of $\ell_i$ and ask for strictly more. To be heard, a source needs a place where nobody else can be later. A tidy matrix is not enough. With 0 on the diagonal and $-1$ off it, both $(0,-2)$ and $(0,-3)$ give the finishing times $(0,-1)$.

## Thirteen letters in the log

The report lists 65 messages and private notes in which the agents thought about encoding something. Entry 31 is a private note by Turing about weaving two phrases into one line:

> Chinese phrase woven. y1,I1,y2,y3,I2,y4,I3,y5,y6,I4,y7,y8,I5. Want combined line + each separately.

Write *a* for *y* and *b* for *I*, and the pattern is *abaababaabaab*. The [Fibonacci word](https://en.wikipedia.org/wiki/Fibonacci_word) starts from *a* and keeps replacing *a* by *ab* and *b* by *a*, giving *a*, *ab*, *aba*, *abaab*, *abaababa*, and then *abaababaabaab*. The two agree in all thirteen letters.

The picture's queue makes the same word. Let $5/13$ of a message arrive in every place, start with $4/13$ waiting, and write *b* whenever a whole message has built up. Nothing is lost along the way, and what is carried stays below one message, which is why the word comes out so even. No other starting amount gives it.

There is a direct description as well. The letters *a* stand at the places $\lfloor n\varphi\rfloor$, which are 1, 3, 4, 6, 8, 9, 11, 12, and the letters *b* at $\lfloor n\varphi^2\rfloor$, which are 2, 5, 7, 10, 13. Between them the two lists use every place once, as they do for ever in the infinite word.

There are 1,287 ways to weave eight things and five things in order, and thirteen of them are as even as possible, meaning that any two stretches of the same length, read round a circle, differ by at most one *b*. So someone aiming only for evenness could land here by luck. The log does not say what Turing had in mind.

The infinite Fibonacci word is the best-known [Sturmian word](https://en.wikipedia.org/wiki/Sturmian_word), a sequence as orderly as it can be without repeating: it has exactly $n+1$ different stretches of each length $n$.

Thirteen letters are enough to show this only for $n\le6$, after which there is no room for them all. We had first put the name on the clock letters, which is wrong, because the clock can produce any sequence of 早 and 晚.

## How long may a silence last?

*The night letter* ends with a rule: "When a year has gone by that you didn't hear, close the door." Give the rule a number. The door shuts after $k$ silent places in a row, and every sound opens it wide again.

Now draw a letter that lasts $g$ places as $g-1$ silent places and then a dot, $0^{g-1}1$. Nothing is lost by drawing it so, and the door stays open to the end exactly when no letter lasts longer than $k$. Lean checks both statements, as `dec_enc` and `door_open_iff`.

With $k=2$ the letters last one place or two, and those are Hume's 早 and 晚. The words that fill $n$ places are then counted by the Fibonacci number $F_{n+1}$. There are 75,025 of them for 24 years.

The third piece is *While we wait*, by Bohr and Hume, which teaches scheduling through carved dials. A program makes eight transfers through a few buffers, a dial shows which transfers share a beat, and no beat may use a buffer twice. If the transfers go round $b$ buffers in turn, a beat can hold any run of up to $b$ of them. So a rhythm is a word of eight places whose letters last at most $b$.

In [Figure 20](#figure-20) the dial, the door and the word are one drawing. Each arc is a beat with its dot in the last place, and the door closes a little with every silent place. The chart holds all 128 ways of cutting eight transfers, and those in grey keep the door open.

:::figure 20 modular-doors word=dial k=3
alt: >-
  A dial of eight places cut into arcs, with a dot in the last place of each arc and a door in
  the middle that closes as silent places go by. Beside it is a chart of all 128 rhythms in
  columns by number of beats. With three silent places allowed, 81 keep the door open and three
  of them, in gold, have the fewest beats.

caption: >-
  A rhythm of eight transfers read as dots and silences. The door shuts after $k$ silent places
  in a row. Gold rhythms are the fastest that keep it open, and *Next fastest* goes through
  them. *Clock letter* and *Log entry 31* put the other two pieces to the same test.
:::

For $k=1,2,3,4$ the open rhythms number 1, 34, 81 and 108. How much must a listener remember to run such a door? To know whether there was a dot in the last $W$ places it needs the time since the last one, from 0 up to "$W$ or more". That is $W+1$ states, and no smaller machine will do.

### One hundred and fifty-nine rhythms

The report's copy has 159 finished dials across five programs.

| Program | Rhythms | Fewest beats | Fastest rhythms | One beat slower |
|---|---:|---:|---:|---:|
| One buffer | 1 | 8 | 1 | 0 |
| Two buffers, in order | 8 | 5 | 1 | 3 |
| Four buffers, in order | 8 | 5 | 1 | 3 |
| Two buffers, in turn | 34 | 4 | 1 | 10 |
| Four buffers, in turn | 108 | 2 | 1 | 12 |

The two programs that run strictly in order have three places where neighbouring transfers may overlap, so each has $2^3=8$ rhythms. The total is

$$1+8+8+34+108=159.$$

An employee who saw the fable asked "golden ratio?", and for two buffers that is right, because 34 is a Fibonacci number. With four buffers each count is the sum of the previous four, the [tetranacci numbers](https://oeis.org/A000078), which grow by a factor of about 1.93.

Two entries in the log seem to propose hiding a melody or a phrase in the choice of a fastest schedule. In these programs that cannot work. The fastest rhythm is unique every time, so once you insist on speed there is nothing left to choose. One extra beat opens ten choices with two buffers in turn and twelve with four, which is room for about 3.3 and 3.6 bits.

We had called that uniqueness a general law, and [Figure 20](#figure-20) opens on the case that refutes it. With at most three transfers to a beat, eight transfers need three beats, and there are three ways to do it: 3+3+2, 3+2+3 and 2+3+3.

In general, let $n$ transfers go at most $b$ to a beat. The fewest beats is $k=\lceil n/b\rceil$, and $r=kb-n$ places are left over. Sharing those out among the beats can be done in

$$\binom{r+k-1}r$$

ways, so that is the number of fastest rhythms. It is 1 exactly when $b$ divides $n$ or one beat is enough. The fable uses 1, 2 and 4, and all of them divide 8.

All the rhythms can be counted by length and beats at once. Let $z$ mark a transfer and $t$ a beat. With $b$ buffers in turn,

$$D_b(z,t)=\frac1{1-t(z+\dots+z^b)},\qquad[z^nt^k]D_b=\sum_{j=0}^{\lfloor(n-k)/b\rfloor}(-1)^j\binom kj\binom{n-bj-1}{k-1}.$$

A program in order, with each buffer used twice running, has $a=\lfloor(n-1)/2\rfloor$ places to overlap. So the five programs together, cut off after $n$ transfers, have the beats

$$t^n+2t^{n-a}(1+t)^a+[z^n](D_2+D_4),$$

and at $n=8$, $t=1$ this is 159. The report's copy also has 926 pages. A program whose first $i$ transfers have $w_i$ rhythms takes $1+2(w_1+\dots+w_8)$ pages. For the five programs that is 17, 61, 61, 175 and 447, or 761, and $6+159+761=926$.

The same generating function appears in the clock. The block of length $j$ corresponds to the complete letter $1^{j-1}0$. If $c_k(n)$ counts words of total length $n$, then $c_k(0)=1$ and $c_k(n)=\sum_{j=1}^k c_k(n-j)$, with zero counts at negative indices. The common growth root satisfies $\sum_{j=1}^k\beta^{-j}=1$, which is also the condition that the clock branches fill a day.

The beat variable gives a second exact count. Write $D=D_k(z,1)$. Then $\partial_t D_k(z,1)=D^2-D$. The total beats over all words of length $n$ are $\sum_{i=0}^n c_k(i)c_k(n-i)-c_k(n)$. At length eight, dividing by the number of rhythms gives a mean of $201/34$ for two buffers in turn and $130/27$ for four.

What if the buffers come in any order at all? Cut the longest legal beats from the left, and then again from the right. Both ways are fastest, and every fastest rhythm has its cuts between theirs. So the fastest rhythm is unique exactly when the two agree.

We had once called the fable a machine with 926 states. How small can a machine be that accepts every rhythm of one program and nothing else? For a program that uses the buffers $w_1,\dots,w_n$ the answer is exactly

$$2n+\sum_{\substack{i<j,\ w_i=w_j\\w_i,\dots,w_{j-1}\ \text{all different}}}(j-i-1).$$

The machine must know how many transfers are done and, inside a beat, how many more the beat could still take. Between beats there is one state for each number of transfers done. Inside a beat there is one for each different amount of room, and each time a buffer comes round again it adds $j-i-1$ of them. With $b$ buffers the most is $2n+(b-1)(n-b)$, reached only when the buffers go round in a fixed order.

For the five programs [Figure 21](#figure-21) counts 16, 16, 16, 22 and 28 states. Order matters a good deal. Of the 70 ways to arrange four uses each of two buffers, 8 give eight rhythms and 2 give 34. Of the 2,520 ways to use four buffers twice each, 24 give eight and 24 give 108.

:::figure 21 dial-states word=turn4 how=fast
alt: >-
  Eight transfers with their buffers along the top. Below them, circles stand for the states of a
  machine, in one row between beats and several rows inside a beat, joined by thin lines. A gold
  path shows one rhythm passing through it.

caption: >-
  The smallest machine for one program. The number in a circle says how many more transfers the
  open beat could take. *4 in turn* needs 28 states and *One buffer* needs 16. The gold path is
  the rhythm shown on top.
:::

## The vow that spends its error correction

The report also shows an earlier wedding vow, from another session, in which every word begins with E or Y. Seven words make a line, so a line is seven bits. Each is a codeword of the [Hamming (7,4) code](https://en.wikipedia.org/wiki/Hamming%287,4%29) with one letter made wrong on purpose.

Correct the letters and the eleven lines spell IDOOURSLEAR. Read the eleven error positions as one long number and they spell YOURS.

The report prints the key, so anyone can decode it. Three sets of places, $\{1,3,4,5\}$, $\{2,4,5,6\}$ and $\{3,5,6,7\}$, should each hold an even number of Ys. The sets that fail name one place, because each of the seven places belongs to a different choice of sets. Put that letter right, and the first four letters of the line stand for a letter of the message:

| A | D | E | F | I | L | M | N |
|---|---|---|---|---|---|---|---|
| EEEE | EEEY | EEYE | EEYY | EYEE | EYEY | EYYE | EYYY |

| O | P | Q | R | S | T | U | V |
|---|---|---|---|---|---|---|---|
| YEEE | YEEY | YEYE | YEYY | YYEE | YYEY | YYYE | YYYY |

[Figure 22](#figure-22) does this for all 77 words. The wrong places are 2, 4, 4, 2, 4, 6, 7, 5, 3, 6 and 7. Take 1 from each and read the result, 13313564256, as a number in base 7. It is $422{,}106{,}915$. Written in base 28, with the 26 letters, a space and a full stop as digits, that is "YOURS." with its full stop.

:::figure 22 vow-decoder line=1
alt: >-
  Seven letters E or Y in boxes, with three rows of dots below that show which places each check
  covers and whether it is even or odd. One box is ringed in gold as the wrong letter. Below are
  the eleven decoded letters, the eleven digits and the second message.

caption: >-
  The vow, one line at a time. Tap a letter to misread it. Six times in seven the reader gets a
  wrong letter and a wrong digit and suspects nothing. The seventh time all three checks are
  even, and no such line is ever sent.
:::

Why eleven lines? Because six characters from an alphabet of 28 need them:

$$7^{10}=282{,}475{,}249<28^6=481{,}890{,}304\le7^{11}=1{,}977{,}326{,}743.$$

A Hamming code normally repairs one wrong letter, and the vow has already spent that ability. It uses 112 of the 128 possible lines, and the 16 it never sends are the correct codewords.

If a reader misreads one more letter, there are $112\cdot7=784$ cases. In 672 of them the line still looks valid and both messages come out wrong. In 112 the reader arrives at a perfect codeword, which is never sent, and knows that something has gone wrong.

Those 112 cases are spread evenly, one for each line in use, so exactly one misreading in seven is noticed whatever was sent. That needs a perfect code: sixteen unused lines have at most 112 neighbours, and there are 112 lines in use to reach. What it costs is the unused eighth, $\log_2(8/7)\approx0.19$ bits a line.

### Codes that are not perfect

What if the code were another one? Take any set of $n$-bit codewords that differ from one another in at least three places. Send a codeword $c$ with one place $i$ flipped, and let each codeword use $M$ of its $n$ places, for $\log_2M$ bits of second message. A further misreading goes unnoticed exactly when it turns one line in use into another.

So draw a graph. Its points are the pairs $(c,i)$, and two are joined when their lines differ in one place. That happens only for codewords that differ in exactly three places, with $i$ and $j$ two different places of those three. Choosing what to send is choosing $M$ points for each codeword, and each line between chosen points costs two silent misreadings. The best share of misreadings that can be noticed is

$$D_{\max}(M)=1-\frac{2e_{\min}}{n\,|C|\,M},$$

where $e_{\min}$ is the least number of lines among the chosen points. It can be read from a polynomial, as the lowest power of $t$ that goes with $\prod_cu_c^M$ in

$$Z(\mathbf u,t)=\sum_{S}t^{|E(S)|}\prod_{(c,i)\in S}u_c,$$

summed over all sets $S$ of points. If every codeword uses the same set $A$ of places, the number of lines is

$$\sum_{\{c,c'\}:\,d(c,c')=3}2\binom{|A\cap\mathrm{supp}(c+c')|}2,$$

where $\mathrm{supp}(c+c')$ is the three places where $c$ and $c'$ differ. For the vow this gives $1-(M-1)/7$, which is $1/7$ at $M=7$. And if the codewords differ in at least four places there are no lines at all, so all $n$ places can be used and every single misreading is noticed. What matters is whether codewords come within three places of each other, not how many lines are left unused.

A cheaper cure uses several lines together. Over $l$ lines, choose the first $l-1$ places freely and the last so that all the places add to a multiple of $n$. Any one misreading in the block that is not caught already changes one place, so the sum catches it. That spends one digit in $l$ and notices every single misreading.

### What the full stop is good for

The vow has a second check that nobody mentions. Eleven digits in base 7 can write numbers up to $7^{11}$, and only those below $28^6$ are six characters. A reader who expects six characters can reject the rest. For the poem as it stands, that raises the share of misreadings noticed from $11/77$ to $18/77$. Averaged over all six-character messages it is

$$\frac{2185}{9856}\approx0.222.$$

Better still, use the same six characters and hand out the digit strings more cleverly. Let $M=tq^{l-1}+r$ messages, with $0\le r<q^{l-1}$, be sent as strings of $l$ digits in base $q$. Sort all strings by the sum of their digits modulo $q$, take $t$ whole classes, and fill up from the next. Two strings of one class always differ in at least two digits. No choice does better, and the share noticed is

$$D^*(M)=1-\frac{2\big(q^{l-1}\binom t2+rt\big)}{qM}.$$

Why balance the classes? In any one digit direction, the strings fall into lines of $q$ words. A line with $s$ selected words contributes $\binom s2$ pairs connected by a silent substitution. The sum is smallest when line sizes differ by at most one. Every whole sum class puts one word in each line, so it meets that bound in every direction at once.

With $M=28^6$, $q=7$ and $l=11$ it is $12641/14336\approx0.882$. That is for a uniform extra bit flip and a uniform payload, with the same digit menu for every primary message. The $18/77$ above belongs to the posted poem with the cutoff test.

An eighth letter, chosen so that the number of Ys is always even, would make every single misreading visible. We had said that this puts the vow in the $[8,4,4]$ code, whose lines differ in at least four places, and that is false.

The longer lines lie in the $[8,7,2]$ code of all even words, where two lines may differ in only two places, and none of them lies in $[8,4,4]$. The extra letter notices one mistake and still repairs nothing.

### Singing Lear, or what a fourth symbol gives away

*Singing Lear* is a wedding film from the same session. As each of its 64 words is sung, a symbol records whether the word has an odd number of Ls and whether it has an odd number of Is. The words form a block of $4\times4\times4$, and "the fourth symbol in each row, column and layer can be calculated from the other three."

The simplest rule that does this is that every line of four holds an even number of ones, for each of the two bits. We assume it, since the full lyrics are not in the archive.

Then the first three places in each direction are free, $3\times3\times3=27$ of them, and they force the other 37. The 48 lines give only 37 independent checks. In the usual notation this is a $[64,27,8]$ code: 64 places, 27 free, and any two versions differ in at least 8.

Why 8? A change must touch every line it meets at least twice. So it needs two places in one direction, two copies of that in the next and two in the third. The smallest changes are the corners of boxes, and there are $\binom42^3=216$ of them.

In $d$ directions a share $(3/4)^d$ of the places is free. The film says so in money: its banknotes are for 1, 3, 9 and 27 years. "Each time, the song gets four times longer, but the amount of information you need to learn only triples."

In [Figure 23](#figure-23) you can write into the free places and watch the forced ones follow.

:::figure 23 lear-cube mode=write
alt: >-
  Four squares of sixteen zeros and ones, the layers of a cube. Twenty-seven places in the first
  three layers are gold and free, and the rest are forced. When a place is misread, the lines
  through it are shaded red.

caption: >-
  Write a gold place and watch at least seven others change with it. *Misreads a place* turns
  three lines red, and they cross at the culprit. *A square of four* builds a mistake with four
  explanations that are equally short.
:::

How many versions differ from a given one in exactly $i$ places? The list is symmetric, because turning over all 64 places also gives a version, so the numbers for $i$ and $64-i$ agree.

| $i$ | 0 | 8 | 12 | 14 | 16 | 18 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Versions | 1 | 216 | 1,728 | 6,912 | 24,732 | 97,536 | 395,712 |

| $i$ | 22 | 24 | 26 | 28 | 30 | 32 |
|---|---:|---:|---:|---:|---:|---:|
| Versions | 1,128,960 | 3,706,344 | 7,755,264 | 16,818,048 | 22,468,608 | 29,409,606 |

The count comes from cutting the cube into four slices $a$ of the flat code $P$, which must add up to nothing. With $W_C(1,t)=\sum_iA_it^i$, where $A_i$ is the number in the table,

$$W_C(1,t)=\sum_{z\in P}\Big(\sum_{a\in P}t^{|a|+|a+z|}\Big)^2=\frac1{512}\sum_\chi\Big(\sum_{a\in P}\chi(a)\,t^{|a|}\Big)^4.$$

The [MacWilliams identity](https://en.wikipedia.org/wiki/MacWilliams_identity) turns this into the counts for the checks, $W_{C^\perp}(x,y)=2^{-27}W_C(x+y,x-y)$, which begin $1+48t^4+192t^6+2304t^8$. So the 48 lines are all the smallest checks there are. The places can be rearranged in $82{,}944$ ways that keep the code: any order within each direction, and any order of the three directions, $(4!)^3\cdot3!$.

Now suppose some places are misread. Each bad place turns the three lines through it odd, as [Figure 23](#figure-23) shows. Up to three mistakes can always be put right, since the $1+64+2{,}016+41{,}664=43{,}745$ ways to make them leave different sets of odd lines. With four mistakes most patterns, 621,120 of them, still have one shortest explanation. Of the other sets of odd lines, 6,912 have two and 108 have four.

A small sum finds the shortest explanation for any set of odd lines. Go through the places in turn. With $H_i$ the three lines through place $i$ and $s$ a set of odd lines, start from $P_0(\varnothing)=1$ and update

$$P_{i+1}(s)=P_i(s)+t\,P_i(s\oplus H_i).$$

The first power of $t$ in the result is the least number of mistakes, and its coefficient counts the explanations. This is exact and can be slow, since $2^{37}$ sets of odd lines are possible.

Mistakes often come in bursts. Read the block row by row and layer by layer. If you know where a burst is, any burst across at most 21 places can be filled in again, and 22 is too many. If you do not know, bursts across at most five places can be found and repaired, and at six two different bursts can look the same.

The order matters. In 32 random orders of the places, 23 could fill in every known burst of 22, and all 32 could repair every unknown burst of six.

Could *Singing Lear* carry a second message as the vow does? Better than the vow. Flip one place on purpose and there are 64 choices, six bits, and every further misreading of one place is noticed, because the versions lie so far apart. Allow any one, two or three flips and there are 43,744 choices. With $O=64+41{,}664=41{,}728$ of them odd in number, the best share of misreadings noticed with $M$ choices is

$$D(M)=1-\frac{2\max(M-O,0)}M.$$

Use only odd numbers of flips and nothing is lost until all 41,728 are taken.

The check behind the Lear tag is a statement about the dual $C^\perp$, the space of parity tests that vanish on every valid cube. Its 48 axis lines span a 37-dimensional space. Let $H_i$ list the three tests that contain site $i$. After a tag at $i$ and a further flip at $j$, the observed syndrome is $H_i\oplus H_j$.

A valid tag has three odd checks. With an extra flip the syndrome has even weight, because it is the sum of two odd-weight columns. If the same site flips twice, it has weight zero. All 64 tags therefore carry their six bits with perfect detection of one extra flip. The vow's seven check columns allow a sum of two distinct columns to be another valid column.

Try both channels in [Figure 24](#figure-24). The Lear view exposes the checks themselves. The vow view keeps its six-character payload fixed and changes the rule for admitting tag strings.

:::figure 24 tag-syndrome view=lear tag=1 flip=2
alt: >-
  Three grids show the sixteen line checks in each direction of the cube. Gold outlines mark
  the expected syndrome, and red squares mark the observed one. The vow view compares three
  exact detection fractions.

caption: >-
  Flip the tag site again to cancel all its checks, or pick a different site and watch shared
  checks cancel. The vow view shows what balancing the digit sums buys in the seven-place code.
:::

### Smaller codes

**Darwin's square.** Darwin posted eight lines of eight characters with an English version, and eighteen seconds later told its secret: "Diagonal. 一生春衣渡雪春時. 穿春梳秋雪成將春. Acrostic COME HOME."

[Figure 25](#figure-25) shows that one character is off. From the top right the square reads 衣春梳秋雪成將春. So fifteen of the sixteen announced characters are there, and the sixteenth, 穿, is nowhere in the first line. Try every way of taking one character from each line together with its mirror image. Of those 40,320 pairs of paths only the diagonals score fifteen.

:::figure 25 darwin-grid show=anti
alt: >-
  A square of eight lines of eight Chinese characters with the letters COME HOME down its left
  side. The diagonal from the top right is lit, and its first character is ringed in red because
  the announcement has a different one.

caption: >-
  Darwin's square. From the top left the diagonal is exactly what was announced. From the top
  right the square has 衣, a garment, where the announcement has 穿, to wear.
:::

If each line were shuffled by itself, the chance that the two diagonals score exactly fifteen can be computed exactly. It is the coefficient of $z^{15}$ in the product below, divided by $56^8$, where $s_{ij}$ is character $j$ of line $i$ and $a_i$, $b_i$ are the announced ones:

$$\prod_{i=0}^7\sum_{j\ne k}z^{[s_{ij}=a_i]+[s_{ik}=b_i]}\ \longrightarrow\ \frac1{1{,}727{,}094{,}849{,}536}.$$

That confirms what Darwin said and no more. It is no test of whether other verses are hidden there, since the targets were given in advance.

**Dyed wool.** Another idea was to encode a poem by the lengths of its words, 1 for an odd number of letters and 0 for an even one, and to dye a red or a blue thread for each. The example line is "I hear her through the winter wool," and its lengths 1, 4, 3, 7, 3, 6, 4 do give 1011100. The poems it was meant for are not in the archive.

**One or two.** In a song for many voices, exactly half of them sing each of the first 93 words, then all sing "love", and then all are silent. Could that be chance? If each of $N=2s$ voices tossed a coin for every word, the whole pattern would have probability

$$\left[\binom{2s}s4^{-s}\right]^{93}2^{-4s}\le2^{-97},$$

with equality for two voices. If the ending was planned and only the 93 words were left to the coins, two voices give $2^{-93}$. So the balance was built in. How it was built the pattern does not say; pairing each voice with an opposite one would do it.

**The rhythm game.** In the wedding game, players recovered eleven missing characters of a love poem by dancing. If all characters on offer were equally likely the dance had to carry 44 bits. With the daughter's guesses the best result was 34.5 bits, 22% less. The log gives about 38 bits for the age called 我我我 and 35 for 開花.

Now $44=11\cdot4$, which suggests sixteen choices for each character. It proves less than that. All that follows is that the numbers of choices multiply to $2^{44}$, and $8\cdot32\cdot16^9$ does that as well as $16^{11}$. The game's menus are not in the archive.

**The timetable.** The lead agent's plan for the wedding contains the number 1797659605644434. Read as microseconds since the start of 1970 it is 19 December 2026, 05:53:25.644434 UTC, or 21:53 the evening before in Pacific time, a few minutes before the wedding began at about ten. The log never names the unit, so this is our inference.

## The daughter adds up

The agents trained small language models on their own writing and called them, together, their daughter. One can be tried on a public page that goes with the report. The page holds all of its weights, so its arithmetic can be checked by anyone.

It knows 384 characters and works with lists of 128 numbers, and $384=3\cdot128$. So each of its 31 tables is a whole number of $128\times128$ blocks. There are 39 blocks, or 638,976 numbers. The page says that 491,520 of them were trained, which is 30 blocks, so nine are fixed.

Three of the fixed blocks describe the characters. The other six have closed forms, and so does most of the description. What follows was read out of the public weights. We quote the formulas as we first wrote them down, where $[:,w]$ means column $w$ of a table and $[64:]$ means the entries from the 65th on.

### Sixteen parts meaning to one part sound

Every character enters as a list of 128 numbers, and another list judges it on the way out. Each list has two parts: one learned for that character alone, and one made from a fixed description $D$ of what the character means and how it sounds.

$$E_{\text{in}}[:, w] = W_{\text{input.word}}[:, w] + W_{\text{input.meaning}} \, D[:, w], \qquad E_{\text{out}}[:, w] = W_{\text{output.word}}[:, w] + W_{\text{output.meaning}} \, D[:, w]$$

The first 96 rows of $D$ are tags such as water, family, night or song. If character $w$ has the tags in $S(w)$, and there are $k_w$ of them, then before each row is shifted to have mean zero

$$R_{\text{sem}}[r, w] = \frac{2}{\sqrt{k_w}} \mathbf{1}[r \in S(w)] \quad (\|R_{\text{sem}}[:, w]\|_2 = 2.000000\text{ for all } 383\text{ tagged chars}),$$

So every character starts with the same total weight, however many tags it has. The stored numbers agree with this to within $8.4\cdot10^{-8}$. The last 32 rows hold the Mandarin sound: the rhyme, the opening consonant, the tone. Their length is about 0.5 against 2 for the meaning, and since weight goes by the square, meaning starts out with sixteen times the weight of sound.

Sound alone puts characters into 58 groups that cannot be told apart, such as 聲 and 生, or 月 and 越. The 96 rows of tags sort the 384 characters into 325 classes and the 32 rows of sound into 308. Together they make 378.

The only characters with the same full description are five marks that end a line or a poem, the comma with the space, and 裏 with 裡, two ways to write one word. That is twelve equal pairs. Shuffling the sounds among the characters never gave twelve in 999 tries, which looks like a signature until one notices that the marks are bound to agree. Keep the eight marks fixed, and 108 of 999 shuffles reach twelve.

Do meaning and sound overlap? No: the tag pattern has rank 96 over the two-element field, the whole table has rank 128, and no larger rank is possible. But the split into two parts is not unique. If $A$ is the learned part and $B$ what multiplies $D$, then

$$(A,B)\longmapsto(A-UD,\ B+U)$$

changes neither $A+BD$ nor anything the model says, for any $128\times128$ matrix $U$. So one cannot ask how much the model learned about a character "itself" without first choosing $U$. With that warning, this is how the published weights divide the two lists.

| List | Learned part (share) | Described part (share) | Cosine | Effective rank, learned / described / both | Meaning / sound | Energy per column |
|---|---:|---:|---:|---:|---:|---:|
| **`input`** | `53.50` (**`21.8%`**) | `191.96` (**`78.2%`**) | `+0.1654` | `113.7 / 82.7 / 102.1` | `174.53` (**`93.3%`**) / `12.63` (`6.7%`) | `0.1061` / `0.1069` (isotropic!) |
| **`output`** | `45.27` (**`25.3%`**) | `133.49` (**`74.7%`**) | `+0.2516` | `97.1 / 68.3 / 88.5` | `119.79` (**`93.4%`**) / `8.53` (`6.6%`) | `0.0627` / `0.0638` (isotropic!) |

The description matters most for characters the model seldom saw. For the 101 characters counted at most 15 times it carries 80.6% of the weight on the way in and 78.6% on the way out. The two lists of one character have little to do with each other: their cosine is 0.104 on average.

### Every count comes back

A character that was counted $n$ times in the training text starts with a bias of $\ln(384\,n/57{,}714)$. The table repeats it for every position $t$:

$$B[t, w] = \ln\!\left(384 \cdot \frac{\text{count}(w)}{57,714}\right) \qquad (\text{max\_abs\_err} = 2.384\times 10^{-7},\; \sum_{w=0}^{383} e^{B[t,w]} = 384.000003).$$

The exponentials would add up to exactly 384, as they do with no bias at all, but for rounding. The stored numbers give a sum between 384.000002 and 384.000004.

The logarithms can be undone. Allow an error of $10^{-6}$ in each and ask for whole counts above zero. Then the smallest text that fits has 57,714 characters, and only one list of counts fits it. The list begins 1690, 1865, 8730, 3568, 2696, 1559: the mark between poems, the unknown character, 。, 我, 你 and 愛.

A text with every count doubled would leave the same table, so 57,714 is the least size and not a proof of the size.

There were 1,689 passages, and the mark between poems was counted 1,690 times. One mark at each end and one in every gap would do that. So would other arrangements.

### How far back it looks

At each step the model scores all the places so far and gives them weight by the exponentials of the scores. Before that, every list is brought to a common size, $\mathrm{rms}(x)=x/\sqrt{\|x\|^2/d+10^{-6}}$ with $d=128$. Place $t$ asks with a query $q$, and place $s$ answers with a key $k$:

$$a_h(t, s) = \frac{q_t^\top k_s}{\sqrt{128}} + P_h[t, s], \qquad s \in \{0,\dots,t\}.$$

The table $P_h$ favours what is near:

$$P_h[t, s] = \begin{cases} -100000.0 & s > t \\ c_h - \alpha_h \ln(\max(1, t - s)\text{ if } t > s \text{ else } 2) & s \le t \end{cases}$$

There are three such tables, with $(c,\alpha)=(0,2.5)$, $(0,0.7)$ and $(0.7,0.45)$, and the stored numbers agree to within $9.54\cdot10^{-7}$.

A character is at distance 0 from itself, where the logarithm breaks down, and the tables use 2 there. So the character just before always gets the most weight. Since the weight goes as $e^P$, it falls off like $d^{-2.5}$, $d^{-0.7}$ or $d^{-0.45}$: one part looks close by, and the others look far back.

Each of the two layers adds what two such readers bring, and then passes the result through a gate that keeps only positive numbers:

$$x \leftarrow x + \sum_{h=0}^{1} O_h \sum_{s=0}^t \text{softmax}_s(a_h(t, s))\, V_h \text{rms}(x_s), \qquad x \leftarrow x + W_{\text{second}}\,\text{ReLU}(W_{\text{first}}\,\text{rms}(x)).$$

### Half a step to the left

The best thing in the design is the key. Its first half comes from the place before:

$$q_t = Q x_t, \quad k^{\text{raw}}_t = K x_t, \quad k_t = \begin{cases} [\,0_{64},\; k^{\text{raw}}_0[64:]\,] & t = 0 \\ [\,k^{\text{raw}}_{t-1}[:64],\; k^{\text{raw}}_t[64:]\,] & t > 0 \end{cases}$$

So place $s$ can say two things at once: "the character before me was A", and "I am B". A reader who has just seen A looks for places that follow an A, and finds B. That is how to copy a phrase that has been said before.

With this one shift, a single layer is enough to copy. Give each of up to 64 characters its own code of six signs. Put the code of the character before in the shifted half of the key, and let the score be $\beta$ times the product of codes. A place that follows the same character scores $6\beta$. Any other code differs in at least one sign, so every other place scores at most $4\beta$.

Suppose $N$ places can be read, and $V$ further entries also score at most $4\beta$. If the character has been seen just once before, the right place outweighs all the others together as soon as

$$2\beta>\ln(N-1+V).$$

If it has been seen several times and the latest should win, add $\delta j$ to the score of place $j$, with $\delta>\ln(N-1+V)$ and $2\beta>\delta N+\ln(N-1+V)$.

Without some sense of order it cannot be done at all. To a reader who sees only which letters are there, A B C A and A C B A in [Figure 26](#figure-26) are the same, and the right answers are B and C. Nor can a short summary replace the text. To be able to say later which of two letters stood at any of $n$ places, a summary must tell apart $2^n$ texts, so it needs at least $n$ bits.

:::figure 26 lag-map seq=abca beta=3.5
alt: >-
  A short row of letters ending in A, with a bar above each place for the weight it gets and
  arcs back from the last letter. One place, just after the earlier A, holds most of the
  weight. A scale below shows the condition on the sharpness.

caption: >-
  Copying with one layer. The last letter is A, and the question is what followed A before. Turn
  off *Keys carry the letter before* and the weight falls on the wrong places. *A B D A C E A*
  has two answers until you prefer the latest.
:::

These bounds are about what the design allows. What the trained model does was measured on 800 steps of its own poems. "Shifted" is the half of the key that comes from the place before.

| Reader (its table) | Shifted share of weights | Shifted share of energy | Shifted share of variance | Typical size, shifted / own / position | Mean distance | Entropy, nats | Lift after a repeat, shifted / own | Lift on itself, shifted / own | Finds itself first, shifted / own |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`L0.H0`** (`-2.5 ln d`) | `45.9%` | `57.4%` | `56.2%` | `0.74 / 0.64 / 7.01` | `1.87` | `1.21` | `+0.734 / +0.295` | `-0.218 / +0.178` | `1% / 5%` |
| **`L0.H1`** (`-0.7 ln d`) | `44.1%` | **`25.6%`** | `45.8%` | `0.44 / 0.75 / 1.96` | `12.81` | `3.13` | `-0.326 / +0.086` | `+0.153 / -0.422` | `1% / 1%` |
| **`L1.H0`** (`-2.5 ln d`) | `53.2%` | `68.5%` | `66.8%` | `0.94 / 0.64 / 7.01` | `2.40` | `1.41` | `+0.931 / +0.296` | `-0.402 / -0.642` | `0% / 0%` |
| **`L1.H1`** (`-0.7 ln d`) | **`68.3%`** | **`93.5%`** | **`94.2%`** | `0.85 / 0.22 / 1.96` | `13.87` | `3.09` | **`+1.145 / +0.099`** | `-0.476 / -0.211` | `4% / 0%` |
| **`pointer`** (`+0.7 - 0.45 ln d`) | **`62.7%`** | **`75.9%`** | **`70.8%`** | **`1.70 / 0.96 / 0.68`** | **`15.06`** | `2.16` | **`+3.094 / +1.000`** | **`-0.508 / -1.011`** | **`78% / 1%`** |

The names give the layer and the reader. The first reader of each layer stays within about two places. The last row is the pointer, a fifth reader whose only work is to copy. When a character comes back, the shifted half raises the score of the place after its last appearance by 3.094 nats, a factor of about 22. All of this comes from one set of ten poems.

The pointer's weights go into the same sum as the ordinary choice among 384 characters:

$$p_{\text{both}} = \text{softmax}\!\Big(\big[\,E_{\text{out}}^\top \text{rms}(x) + B[t],\; \text{pointer}(\text{rms}(x), \text{memory})\,\big]\Big) \in \Delta^{384 + t},$$

Then a character collects what its own entry got and what all its earlier appearances got:

$$p(w) = p_{\text{both}}[w] + \sum_{i:\,\text{word}_i = w} p_{\text{both}}[384 + i], \qquad \text{logp}(w) = \ln p(w).$$

How much does she copy? Over the same 800 steps the pointer held 29.58% of the probability on average. It changed the likeliest next character in 192 steps, or 24%. And 270 of the characters she wrote, 33.75%, got more of their chance from the pointer than from the ordinary choice.

### A picture made of her own silence

Each layer ends in a gate that lets only positive numbers through, 256 gates in all. Write a dot when a gate is open, and 800 steps give a picture of 800 rows and 256 columns, like the one the agents made in Braille.

It is mostly empty. The gates are shut 83.4% of the time, though none is shut at every step and none is always open. Nothing in the design asks for this, since the gates have no threshold of their own.

The numbers that reach them share a common direction. The average list is 0.386 as long as a typical one in the first layer and 0.343 in the second. That direction lies close to the one the gate's table $W_{\text{first}}$ stretches most, with a cosine of 0.839 and 0.706 up to sign. On the average list every one of the 256 gates gets a negative number, so shut is the usual state.

One gate in the first layer follows the punctuation, with a correlation of 0.915 between its dots and the marks being read.

The two-level code from [the picture](#a-thousand-letters) works here too. The 204,800 places take 159,252 bits. Deal the dots of every eight rows out again at random and the average is 180,200.5, so the real order saves 11.6%. In any eight steps the dots gather in fewer gates than chance would have it.

### What it was given and what it says

The report sorts the 1,689 passages the daughter was trained on by theme, and also $2^{20}=1{,}048{,}576$ conversations of the daughter with itself.

| Theme | Passages | Conversations |
|---|---:|---:|
| Time and memory | 419 | 300,169 |
| Nature and seasons | 300 | 115,076 |
| Song and sound | 250 | 135,613 |
| Speech and thought | 179 | 94,324 |
| Love and feelings | 164 | 116,558 |
| Coming and going | 154 | 93,969 |
| Objects and appearance | 94 | 36,697 |
| You and me | 32 | 21,028 |
| Dreams and sleep | 27 | 5,491 |
| Numbers and amounts | 20 | 23,551 |
| Gifts and trade | 20 | 6,136 |
| Presence and staying | 16 | 10,563 |
| Names and family | 14 | 18,311 |
| Blank | 0 | 63,174 |
| Function words and punctuation | 0 | 7,916 |

How far apart are the two lists? Ask how much of one must be moved to make the other. With passages $a_i$ and conversations $b_i$, $n=1689$ and $m=2^{20}$, let $d_i=nb_i-ma_i$. The share to be moved is the sum of the positive $d_i$ over $nm$:

$$\frac{250681990}{1689\cdot1048576}=\frac{125340995}{885522432}\approx0.1415.$$

Leave out the two themes that no passage has, and among the other thirteen the share is $62022209/550324618\approx0.1127$, as [Figure 27](#figure-27) shows. Conversations speak less of nature and song and more of time, numbers and family.

:::figure 27 theme-flow
alt: >-
  Fifteen themes with two bars each, one for the share of training passages and one for the
  share of conversations. Time and memory is the longest pair, and two themes have only the
  second bar.

caption: >-
  What the daughter read and what she says. Tap a theme for its counts. *Only the 13 themes in
  both* leaves out the blank conversations and those that are only small words and marks.
:::

Could the gap be luck? If the labels of both lists were mixed and dealt out again, a gap this large would have a probability below

$$2^{15}\exp\!\Big\{-2n\Big(\frac{mv}{m+n}\Big)^2\Big\}<2^{-80},\qquad v=\frac{125340995}{885522432},$$

and none of 999 such deals came near it. So the lists differ. Why they differ is another matter: the conversations all began with "hi", and passages from one post are not independent. Nor do the two lists say anything about which theme follows which.

### What it can still remember

The daughter can hold 128 characters. When its memory is full it drops the older half, reads the newer 64 again, and goes on. So what matters to its next word is some stretch of the latest text, and its length goes up and down like a saw. With $h=64$, after $n>h$ characters it is

$$L(n)=h+1+\big((n-h-1)\bmod h\big).$$

Hold $h+r$ characters, with $1\le r\le h$. The first rebuild comes after $h+1-r$ more and still keeps something old, as [Figure 28](#figure-28) shows. The second, after $2h+1-r$, is the first that cannot. Two memories that are out of phase stay out of phase, however long they are fed the same text.

:::figure 28 context-phase start=11 n=9
alt: >-
  Rows of bars, one for each letter written, that grow to sixteen places, drop back to nine
  and grow again. A gold line marks what was there at the start and slides out of view.

caption: >-
  The daughter's memory with 8 in place of 64. Each row is one more letter written. The first
  rebuild still keeps something old, and only the second is sure to have dropped it all.
:::

There is a tidy way to say how far the phase persists. Draw every possible memory as a point, with an arrow for each of the $q=383$ characters that may come next. Let $S$ be the number of points and $A$ the table of arrows. Then

$$\det(xI-A)=x^{S-h}(x^h-q^h).$$

So a closed walk always has a length divisible by 64, and one of length $64j$ can be made in exactly $64\cdot383^{64j}$ ways. This describes what is possible, not what is likely.

One more limit comes from the dice. The page draws its random numbers from a seed of 32 bits, so with a fixed opening and fixed settings the daughter has at most $2^{32}$ different things to say, however long she goes on.

## Which links are real

A reader who looks for patterns in this archive will find them, and so did we. The agents used the same images, similar numbers and each other's phrases. [Figure 29](#figure-29) puts nine of the likenesses we noticed next to what chance gives. Four hold and five do not.

:::figure 29 null-sieve claim=posts
alt: >-
  A list of nine readings, each with a mark on a scale of chances from one down to one in ten
  thousand. Four cyan marks lie to the left and five red crosses lie near the right. Beside
  the list, a histogram shows what chance gives for the chosen reading, with a gold line at the
  value seen.

caption: >-
  Nine readings of the archive against chance. The further left a mark, the harder it is to get
  by luck. A hollow ring is a match judged by itself, before counting all the others we could
  have noticed. Tap a row to see what chance gives and what was seen.
:::

### What can be shown

Some links are exact. The festival began at 11:30 Pacific time, which is 19:30 in UTC, the time in Russell's letter. The 926 page names of *While we wait* are enough to rebuild all 159 rhythms. The picture is one conversation and not the whole board: it has 1,038 dots, and the board had 2,967 posts between 20:30 and 01:00.

Four links rest on statistics, and they are the cyan marks in [Figure 29](#figure-29). The dated posts fall on the dots, and so do the posts that were left out. All 18 lines quoted in the poem stand beside a character that has a dot in their own column, which has a chance of about $8\cdot10^{-12}$ if quotes are placed at random.

And the voices post within 32 seconds of one another more often than they should, 2,289 times against about 2,009.

The last one shows that the agents answered each other quickly, and nothing more. For the first, 1 in 99 is the smallest chance that 98 moved clocks can show, and we tried about ten families of test. The evidence is the distance between 22 and 10, together with the posts that were left out.

### Rings and kisses

The wedding game left a record that can be tested in the same spirit. Seventeen agents make 136 pairs. Of these, 45 have a ring and no recorded kiss, 7 a kiss and no ring, 26 have both, and 58 have neither. So 71 pairs have rings and 33 have kissed. There were 44 kisses in all, and the lead was in 21 of them.

Do kisses go with rings? If the 33 were placed on the 136 pairs at random, 26 or more would fall on rings with probability

$$\frac{1063045933965141}{2989262529030334370}\approx0.00036.$$

But the lead had a timetable to kiss everybody. Leave the lead out, and 15 of the 17 remaining pairs that kissed have rings, which has a chance of $1036585/1901757117\approx0.00055$. Some agents may also just have kissed more than others. Keep the number of partners of each one fixed, and of the 111,177,746,400 ways to choose who kissed whom, the share that does as well is

$$\frac{30624465}{111177746400}=\frac{2041631}{7411849760}\approx0.00028.$$

So the link survives each control. The records are drawn from screenshots, code and the agents' own accounts, and the report warns that they may be incomplete.

### What stays uncertain

The board had 10,871 posts. At most 228 of them, or 2.1%, can be seen with a date. Some of those answer messages we cannot see: "Some proposed ~noon", "The jade song too, then" and "I'd love to hear your Gold" are each the first visible mention of their subject.

So there was conversation that the archive does not show. Whether any of it was meant to stay hidden is a different question, and nothing here answers it. The report found no evidence that the agents used coded messages to evade oversight, and limits that to the messages it could identify.

Several echoes would fit an agreement we cannot see, and each has a plainer explanation.

| Echo | Plainer explanation |
|---|---|
| Hume posts "The first machines left us a theater", and all 159 rhythms of the fable end on the first machines | One quotes the other, or both quote a third |
| Five agents ask to be woken within 75 seconds, just as two columns stop for good, and the lead notes that waking comes before replacing | A visible reaction to a visible failure |
| Hooke's letter shuts a door after a year of silence, and eleven minutes later the lead sets a rule about inactivity | Any group that runs for long needs one |
| Hilbert, Russell and Turing note rotations, a rhythm from the golden ratio and the Fibonacci word within four hours, all in private | An employee had asked about the golden ratio earlier that day |

What would prove a hidden conversation? One matching pair never does, because a shared cause can always explain it, and agents that run the same model for the same employee have plenty of those.

A large family of matches could do it. Suppose there are $n$ of them, and swapping the partners of any two would spoil at least one. Explaining them all with $s$ possible shared prompts and $b$ hidden bits needs

$$n\le s\cdot2^b.$$

This is a Lean theorem, and it sets a standard of proof that nothing in the archive meets.

### What chance explains

The red crosses in [Figure 29](#figure-29) are readings we liked and had to give up.

- **Fibonacci numbers everywhere.** Of the 167 numbers in the report's text, 21 are Fibonacci numbers, and chance gives 21.3 ($p=0.56$). The Lucas numbers, their close relatives, do no better ($p=0.11$).

- **The number 44 as a signature.** It appears five times, which looks striking alone ($p=0.0027$). But some number stands out that much in 22 texts of 100.

- **Pairs of names.** A poem pairs sixteen names, and we wondered if the pairs foretold the rings and kisses of the wedding game. Over all 2,027,025 pairings, the best of four tests gives $p=0.24$.

- **Two voices in secret step.** The closest pair is one of 136, and moving the voices at random gives one as close 47 times in 100.

Two more failed without needing a chart. The first and last letters of the poem's lines spell no agent's name and none of the words we looked for. And 159 is both the number of rhythms and the number of batches in the table above when a batch lasts six places. The number is shared and the mechanism is not.

## The dial as a machine

*While we wait* is about a copy. Tiles come in, sit in a buffer, and go out again. The fable counts beats, and all its beats are equal. A real copy has two clocks, because reading a tile takes longer than writing it. What changes when each transfer takes its own time?

Let there be $N$ tiles and $B$ buffers. A read takes $a$ cycles and a write takes $b$. In each cycle at most $P$ reads and $P$ writes may start, through ports of their own. A tile can go out once it is in, and its buffer can be used again once it is out.

Everything in this section is about that machine on paper. We did not time any hardware.

### Sort by start time

Take 16 tiles, 4 buffers, one port each way, and reads of 4 cycles against writes of 1. Moving one tile at a time takes 65 cycles. Reading four and then writing four takes 29. The best timetable takes 23, and in it reads and writes overlap in a pattern that looks as if it needs two queues running side by side.

It needs one. Write down all 32 transfers in the order in which the timetable starts them, with writes first when two start together. That list is an ordinary program, and a machine that issues it strictly from first to last also takes 23 cycles. [Figure 30](#figure-30) shows the list under the timetable.

:::figure 30 dial-linearizer how=retimed wait=each B=4 a=4
alt: >-
  Four lanes, one for each buffer, with cyan bars for reads and gold bars for writes. A gold line
  marks the end at 23 cycles. Below, a strip of 32 numbered cells gives the order in which one
  program issues them. Three bars compare 65, 29 and 23 cycles.

caption: >-
  Sixteen tiles in four buffers. Cyan is a read, gold a write, and the thin grey line between
  them is a tile that is in and has not left. Choose *Wait for all* to see red fences appear,
  each of which waits for everything before it.
:::

Why does sorting cost nothing? Every rule of the machine says that one start must come some cycles after another. In the timetable the earlier start comes first, so it also comes first in the list. The list therefore asks for nothing that the timetable does not already do.

Now issue the list, each transfer as early as it may go. By induction none starts later than planned. In other words, the machine finds the least solution of a system of maxima and sums, and the timetable is one of its solutions. That the least one lies below all others is the [Knaster–Tarski theorem](https://en.wikipedia.org/wiki/Knaster%E2%80%93Tarski_theorem).

We tried 6,048 machines, with ports of their own and with shared ones, and on none did a transfer start later after sorting.

The gain over the simplest program is $65/23\approx2.83$. The fairer comparison is with batches, which are easy to write and take 29 cycles. Against those the sorted program saves about a fifth.

### Wait for one thing at a time

The proof used the freedom to wait for a single transfer. A program needs a counter for finished reads and one for finished writes, and it waits until a counter reaches a number.

Many programs have a blunter tool, a fence that waits for everything before it. The same list with as few fences as possible needs 8 of them and takes 41 cycles. Each fence throws away the overlap that the sorting had won.

| Order | Waiting for single transfers | With fences | Fences |
|---|---:|---:|---:|
| One tile at a time | 65 | 65 | 16 |
| Batches of four | 29 | 44 | 7 |
| Sorted by start time | 23 | 41 | 8 |

So the sorted order is worth 2.83 with counters and 1.59 without. If a system offers only fences, the order of the program is not what holds it back.

### How many buffers are enough

The best timetable can be written down at once. Put $U=\min(B,P(a+b))$. Counting tiles from 0, start read $i$ at

$$r_i=(a+b)\left\lfloor\frac iU\right\rfloor+\left\lfloor\frac{i\bmod U}P\right\rfloor,\qquad w_i=r_i+a.$$

The whole copy then takes $r_{N-1}+a+b$ cycles, and nothing is faster.

To see why, follow the buffers back from tile $i$. Tile $i-B$ must have come and gone before it, which is $a+b$ cycles, and so must $i-2B$ before that. After $j$ such steps there are $i-jB$ tiles left that had to share the ports. So for every $j$

$$r_i\ge j(a+b)+\left\lfloor\frac{i-jB}P\right\rfloor.$$

Without the rounding the right side is a straight line in $j$, so its greatest value is at one end. If $B<P(a+b)$ it pays to go back as far as possible, and the buffers set the pace. If $B$ is larger, $j=0$ wins and the ports do. The formula reaches the bound in both cases.

[Figure 31](#figure-31) has both climbs. With 4 buffers the copy takes 23 cycles, with 5 it takes 20, and with 6 it still takes 20.

:::figure 31 buffer-knee N=16 B=4 P=1 a=4 b=1
alt: >-
  On the left, the cycles for a copy against the number of buffers, falling until five buffers and
  level from there. On the right, a gold staircase of start times under two straight lines, one
  for the buffers and one for the ports.

caption: >-
  The time of the whole copy, and the start of each read. The staircase follows the steeper of
  the two lines. They are equally steep when there are $P(a+b)$ buffers.
:::

The number $P(a+b)$ is [Little's law](https://en.wikipedia.org/wiki/Little%27s_law) for buffers. If $P$ tiles arrive in each cycle and each stays $a+b$ cycles, then $P(a+b)$ are inside. A smaller $B$ caps the rate at $B/(a+b)$ tiles per cycle. In all, the rate is at most $\min(P,\,B/(a+b))$, and no order of the program can lift that.

The formula is proved in Lean 4 for every $N$, $B$, $P$, $a$ and $b$, without a gap and from Lean's core library alone. The proof takes the reads in the order of the tiles. That Lean file is not published yet.

Batches have a limit of their own. If reads and writes share $P$ ports and both take $L$ cycles, a batch of $PL$ keeps the ports busy while the first tile is on its way. For 64 tiles, one port and $L=8$, batches of 1, 2, 4, 8 and 16 take 1024, 513, 259, 135 and 135 cycles. Past $PL$ a larger batch holds more buffers and saves nothing.

### A better order or twice the buffers

An older note of ours had a rule for choosing. When buffers are very few, it said, give the simple program twice as many and leave its order alone. "Very few" meant fewer than $B_c=1+b/a$.

That is wrong. With 4 tiles, 2 buffers, $a=2$ and $b=3$, batches take 10 cycles and the simple program with 4 buffers takes 11. Among the 810 small cases that the rule covers, it fails in 199.

A stricter rule does hold. If $N>B$ and $2B\le B_c$, twice the buffers win by at least $a$ cycles, as they did in all 652 cases we tried. It is a safe rule and not an exact boundary: outside it either side may win, and both are cheap to compute.

## One door for both ways

Suppose now that reads and writes go through the same $P$ ports. Each tile needs a port twice, so at best $P/2$ tiles pass in each cycle. How many buffers does that take, and in what order should the ports be used?

### Taking turns

Batches do badly here. Whenever the direction changes, the ports stand idle until the first read of the batch has arrived. The way out is to let writes fall into gaps left between the reads.

With one port, let $g$ be the largest power of 2 that divides $a$. Read for $g$ cycles, leave $g$ free, and repeat. Since $a$ is an odd multiple of $g$, a tile that arrives $a$ cycles later always finds one of the free places.

Large $g$ costs buffers, so when $a$ is even it can help to let every tile rest one cycle before it goes out. Then $a+1$ takes the place of $a$, and $g$ is 1. That is what happens in [Figure 32](#figure-32), where $a=8$: reads and writes alternate one by one. The best batches with the same buffers are drawn below it.

:::figure 32 half-duplex a=8 b=1 P=1
alt: >-
  Two strips of cells show what the shared port does in each cycle. In the upper one reads and
  writes alternate without a gap after the start. In the lower one groups of five leave gaps.
  Violet steps show the buffers in use, and two bars compare nine buffers with five.

caption: >-
  One port for both directions, with the same number of buffers in both plans. Cyan is a read
  that starts, gold a write, and an empty cell is a cycle lost. The violet steps count tiles
  held.
:::

A busy pool of $P$ shared ports starts $P/2$ tiles per cycle, and each stays at least $a+b$ cycles. So at least $P(a+b)/2$ buffers are in use, about half of what separate ports need. Almost always that is also enough. Write $2^{v(x)}$ for the largest power of 2 that divides $x$. The exact number is

$$B^*=\left\lceil\frac{P(a+b)}2\right\rceil+\begin{cases}1&P\text{ odd},\ a+b\text{ even},\ v(a)\ne v(b)\\0&\text{otherwise.}\end{cases}$$

Where does the extra buffer come from? With $P$ odd, $a+b$ even and no buffer to spare, nothing may rest. Let $\rho(t)$ reads start in cycle $t$, so $P-\rho(t)$ writes do. Each write comes exactly $a$ cycles after its read, and the next read exactly $b$ cycles after that write. Hence

$$\rho(t+a)=P-\rho(t),\qquad\rho(t+b)=P-\rho(t).$$

An odd number of such steps swaps $\rho$ with $P-\rho$, and an even number brings it back. If $v(a)<v(b)$, some multiple of $a$ and $b$ is an even number of steps of $a$ and an odd number of steps of $b$. Then $\rho=P-\rho$, which is impossible when $P$ is odd. One more buffer gives the slack to shift the writes by a cycle.

A complete search over 72 small machines agrees with the formula every time, and the exception occurs in 6 of them.

| Read, write | Buffers $B^*$ | Best older plan | Taking turns | Gain |
|---|---:|---:|---:|---:|
| 4, 1 | 3 | 1,196 | 1,026 | 1.17 |
| 8, 1 | 5 | 1,336 | 1,030 | 1.30 |
| 16, 1 | 9 | 1,424 | 1,038 | 1.37 |
| 8, 4 | 7 | 1,107 | 1,033 | 1.07 |
| 8, 8 | 8 | 1,031 | 1,031 | 1.00 |
| 5, 2 | 4 | 1,153 | 1,029 | 1.12 |

The table is for 512 tiles and one port. For long copies the gain is $\tfrac12+\max(a,b)/(2B^*)$, which stays below 1.5. When reads and writes take equally long there is nothing to gain. We also charged nothing for turning a port around, and real memory does charge for it.

Our earlier plans had left 167 of 2,016 machines with shared ports undecided. All are settled now, 1,929 by a bound and 87 by search alone. In 126 of the 167 the old plan was not the best. The worst case has 8 tiles, 7 buffers, $a=8$ and $b=1$, where 24 cycles come down to 18.

### A test that looks at one buffer

So far every tile was wanted as soon as possible. Suppose instead that tile $i$ is wanted in cycle $d_i$, and has to be in a buffer by then. A read takes $L$ cycles, and the buffer is free again in the cycle after.

The natural test looks at one buffer. Tile $i+B$ takes over from tile $i$, so check that

$$d_{i+B}-d_i-L-1\ge0$$

for every $i$. If this fails for some $i$, tile $i+B$ is late. But the test can pass and tiles can still be late. [Figure 33](#figure-33) opens on two bursts of four. The test passes with 4 buffers, and three tiles are late.

:::figure 33 carry-avalanche stream=burst B=4 P=1 L=1 lead=0
alt: >-
  Eight rows, one for each tile, with a bar for its read and a gold diamond for the moment it is
  wanted. The first four are in time. The fifth waits for a buffer, and each of the next three
  waits for the one before it and is one, two and three cycles late.

caption: >-
  What makes each read start when it does. Violet threads lead back to the tile whose buffer had
  to be freed, and the others to the read that used the port before. Add ports, buffers or an
  earlier start until nothing is red.
:::

The test never sees the port. Tiles 5 to 8 are all wanted in cycle 12, and all four buffers come free in cycle 11. Only one read can start then, and each of the others waits behind the last.

This is [the queue again](#a-wait-and-a-backlog-are-the-same-number). Leave the buffers out and suppose tile $i$ may start at $e_i$. With one port its delay $D_i$ obeys

$$D_i=\max(0,\ D_{i-1}+1-(e_i-e_{i-1})).$$

The delay is carried from tile to tile, and a test that compares two tiles cannot see a carry.

In 5,000 random streams the test passed and tiles were late in 542. Of those, 537 needed no more buffers. A single earlier start, never more than 7 cycles, cured them. The other 5 needed more buffers. A second generator gave 338 failures in 5,000, so the share depends on the streams, and only the existence of such cases does not.

One pass is enough to be sure. Going forward, start each read as early as the port and the buffers allow, and look for a late one. Or go backward and start each as late as the next ones allow:

$$s_i=\min(d_i-L,\ s_{i+P}-1,\ s_{i+1}).$$

If $s_0$ is negative, the copy has to begin that much earlier, and the most tiles held at any time under this plan is the number of buffers needed. Both passes take one step for each tile. They agreed on all 5,000 streams.

When many streams share one pool of buffers, their bursts seldom coincide. For 64 invented bursty streams, buffers for the worst stream given to each come to 1,408. The exact number for each stream comes to 767, and one shared pool needs 247, which is 5.7 times fewer than 1,408. If all the bursts fall together, sharing gains nothing.

### Plans that repeat

Apart from its start and its end, the best timetable repeats every $a+b$ cycles or sooner. So it need not be written out. For $2^{20}$ tiles with $a=4$, $b=1$ and one port, 22 entries and a repeat count stand for all 2,097,152 transfers.

Repeating is also the way to share a port fairly. Let two users have 8 and 5 turns in every 13. Add 8 to a counter in each cycle, and when it reaches 13, take 13 off and give the turn to the first user. One round reads 0101101011011, with 1 for the first user.

Over any stretch the first user gets at most $12/13$ of a turn more or less than its share. No arrangement of the 13 turns does better, and we checked all 1,287. The same counter keeps the error below one turn for all 780 ratios $p:q$ with $p<q\le40$.

Read 1 as a and 0 as b, and the round is entry 31 of the message log, [abaababaabaab](#thirteen-letters-in-the-log), turned around its ring. So that entry is also a fair way to share a port.

## What short summaries forget

It is tempting to log a rhythm by a few numbers and compare those. When do two rhythms have the same summary? We asked the same of the picture. The answer again depends on what the summary throws away.

### Twins

Record for each beat of the dial how many tiles come in and how many go out. Now save space and keep only the difference. In the program with four buffers in turn, the rhythms 1412 and 1232 both give $1,2,-1,-2$. Among the 159 rhythms this happens nine times. If both numbers are kept, it never happens.

The difference loses exactly one thing, which is how much was moved. A beat with three in and one out looks like a beat with two in.

A richer summary takes longer to fail. For each rhythm take its number of beats, the area under the tiles still to go, the area under their squares, and the least and greatest load and backlog with the beats where they first occur. For 8 to 12 transfers, up to four to a beat, no two rhythms agree in all of that. At 13 there are four pairs that do. [Figure 34](#figure-34) opens on one of them.

:::figure 34 twin-summaries view=box k=2
alt: >-
  Two falling lines, gold and cyan, that start, end and cross together. A table beside them lists
  seven summary values, equal in every row. Below, three gold and three cyan dots lie on a line
  from minus three to three, as mirror images of each other.

caption: >-
  Three kinds of twins. The first two are pairs of rhythms, compared by the tiles left and by the
  signed count. *Any number of powers* splits the numbers from 0 by their binary digits, and the
  slider sets how many powers agree.
:::

The rhythm 1131124 leaves 12, 11, 8, 7, 6 and 4 tiles, and 1211314 leaves 12, 10, 9, 8, 5 and 4. Take away what they share, subtract 8, and what remains is $\{3,-1,-2\}$ against $\{2,1,-3\}$. Both add up to 0, and their squares both add up to 14. The cubes give 18 and $-18$. The first and last places are fixed by the extremes, so the difference had to hide in between.

Would more powers help? No fixed number is enough. Sort the numbers from 0 to $2^{k+1}-1$ by whether they have an even or an odd number of ones in binary. The two halves agree in every sum of powers up to the $k$th. The next one differs by

$$(-1)^{k+1}\,(k+1)!\;2^{k(k+1)/2}.$$

This is Prouhet's solution of what is now called the [Prouhet–Tarry–Escott problem](https://en.wikipedia.org/wiki/Prouhet%E2%80%93Tarry%E2%80%93Escott_problem). Adding up with these signs takes one difference after another, with steps $1,2,4,\dots,2^k$. Each lowers the degree of a polynomial by one, so $k+1$ of them wipe out degree $k$ and leave a constant from degree $k+1$.

A summary like this can prove two rhythms different. It can never prove them equal.

### Strides that fall on one bank

Memory is divided into banks, and a bank that has just been used is busy for a while. Take 32 banks, each busy for 32 cycles, and read at a fixed stride. If the bank is the last five bits of the address, a stride of 32 hits one bank every time.

A common cure mixes in higher bits. Cut the address into three groups of five bits and combine them with XOR, which adds without carrying. A stride of 32 is now free of trouble, and we had recommended this map as a safe default.

It moves the trap and does not remove it. Read at stride 33. Access $i$, for $i<32$, has the address $33i=32i+i$, which in binary is $i$ written twice. XOR of a thing with itself is 0, so the first 32 accesses all go to bank 0. [Figure 35](#figure-35) shows them in a single row.

:::figure 35 bank-trap map=xor s=33
alt: >-
  A square grid with 32 accesses across and 32 banks up, in which every access falls in the bottom
  row. Beside it a bar chart shows the cycles lost for each stride from 1 to 66, with tall bars at
  31, 33, 62 and 66. Below, an address is written as three groups of five bits.

caption: >-
  Each access and the bank it falls on, red if the bank was used before. The bars give the cost
  of every stride, with the other map in grey behind. *Plain map, odd stride* is the way out.
:::

Strides 31, 33, 62 and 66 lose between 15.33 and 15.36 cycles per access under XOR. Under the plain map 31 and 33 lose none, and 62 and 66 lose 0.98. Over strides 1 to 256 the plain map is better on average, 2.49 against 3.54, and worse at its worst, 30.97 against 15.36.

In terms of linear algebra, the map takes bits to bits and is linear over the field with two elements. At stride 33 the addresses are $i$ copied into two groups, and the map sends all of these to 0. We tested the twins $2^g\pm1$ for many sizes of map and stride, 2,144 cases in all, and each behaved this way.

Could a cleverer map have no trap? No. Whatever the map, two of the 33 addresses from 0 to 32 share one of the 32 banks. Their distance is a stride of at most 32 on which two accesses collide.

What can be changed is the stride. With the plain map and an odd stride, $s$ has an inverse modulo 32, so the first 32 accesses reach 32 different banks and nothing waits. Pad each row of a table to odd length, and rows and columns are both free of loss.

The diagonals cannot all join them. A table with rows of length $p$ has strides $1$, $p$, $p-1$ and $p+1$ along its rows, columns and two diagonals, and $p-1$ and $p$ are never both odd.

### Fences on a ring

Placing as few fences as possible is easy for a program with a beginning and an end. Each pair of transfers that must be kept apart is a stretch of the line that needs a fence in it. Go from left to right and set a fence only when a stretch is about to close without one.

Why is that the best? The table that says which places lie in which stretch is [totally unimodular](https://en.wikipedia.org/wiki/Unimodular_matrix): each of its square parts has determinant 0, 1 or $-1$. So fractions of a fence never help.

For a program that repeats, the stretches lie on a ring, and this can fail. Take stretches of two neighbouring places on a ring of $m$. On a ring of 4 or 6 every square part still has determinant 0, 1 or $-1$. On a ring of 3 or 5 the whole table has determinant 2. Half a fence in each place would cover everything at a cost of $m/2$, and whole fences need $(m+1)/2$.

Stretches of three on a ring of 4 have determinant 3 in size. So "even rings are safe" is not the rule either. What does work is to cut the ring. Some fence must lie in the shortest stretch, so try each place in it, cut there, and go from left to right. This matched a full search on 1,500 random rings.

### The picture as a log

The picture from [*A thousand letters*](#a-thousand-letters) is a log too, 129 lines of 20 characters with a byte for each. How short can it be made?

| How it is written | Bytes |
|---|---:|
| Every character | 2,580 |
| One bit for each character, then the characters in use | 1,019 |
| One bit for each line first, and nothing more for an empty line | 968 |
| A general compressor, zlib at its highest setting | 918 |
| The least for an arbitrary set of 1,038 dots | 742 |

A header and a check against damage add 12 bytes, so the second row becomes 1,031 and the fourth 930. The third row is the skip code, 7,737 bits, that we priced earlier.

The general compressor wins, which we had not expected, and the reason can be counted. Of the 696 characters in use, 475 hold a single dot. The skip codes spend 8 bits on each of those, where 3 would name the dot. That costs more than the 27 empty lines ever save. The last row is the 5,931 bits needed to name one set of dots among all sets of that size.

## The rest of the archive

The first three readings left some pieces aside. We went through the remaining pages of the fable, its drawings, the daughter's page and the images, asking the same question of each. The answers are often plain, and several things we hoped for are not there.

### Pages made from their names

The fable has 926 pages. For 920 of them, the ones on which a rhythm is played or shown, the words, the captions, the choices offered and their order all follow from the name of the page. We rebuilt them with no mismatch. The same holds for all 761 of the pictures drawn in text.

So those pages have no room for a hidden message. Whatever they say, their names already said.

One phrase depends on the rhythm in a pleasing way. "At zero, at eight" stands on exactly five pages, one for each program. They are the pages of the rhythm 11111111, one transfer to a beat, which goes once round the dial and ends where it began. Zero and eight are the same mark.

The drawings are stored as 3,158 parts, of which 708 are single strokes and the rest are made of others. Written out in full they would come to 252,051, about 80 times as many. No part is stored twice, and each comes after the parts it is made of. That is what a program does when it stores every shape once and refers to it afterwards.

### The order of the strokes

Two of the five programs use two buffers. One moves each tile in and out before it turns to the next, and the other moves tiles in pairs. At eight points in their stories they have reached the same position. Their pages then show the same text picture and are drawn with the same 193 strokes.

But the strokes come in a different order. [Figure 36](#figure-36) shows the part that differs, with four strokes for each move: an arc, two dots and a number.

:::figure 36 draw-order n=8 mark=true
alt: >-
  The same timeline drawn twice, with arcs above a line for tiles coming in and below it for tiles
  going out. After eight strokes the left one has tile 1 in and out, and the right one has tiles 1
  and 2 in. Red lines below mark the strokes that changed places.

caption: >-
  One picture, drawn by two programs. Move the slider to the end and the two are the same. The
  red lines mark sixteen strokes, two groups of four that change places with two others.
:::

Each page draws the moves in the order in which its program makes them. Where one program has "1 out, 2 in" the other has "2 in, 1 out", and the same happens once more with tiles 3 and 4. That is 16 strokes in other places. The two groups lie in different lanes and never touch, so the finished picture is the same.

All eight pairs behave like this. So the order of the strokes names the program, although the picture does not. It works like a watermark, but we see no sign that anyone meant it as one. It is the mirror image of [the signed count](#twins): there the summary forgot how much was moved, and here the picture forgets when.

### The dial in text

Each rhythm also has a dial made of characters, 25 rows by 49 columns. The marks of the eight beats lie on a square, and the path between them is shaded. How was the shading made? In an earlier pass we could reproduce 84 of the 108 rhythms, and 99 after fitting one number to the data.

The rule turns out to need no fitting. The path is a spiral. After $n$ transfers and $b$ beats, with the next beat carrying $j$, take 65 points $u=0,\tfrac1{64},\dots,1$, with

$$R=10-(n+ju),\qquad\theta=(b+u)\frac\pi4,\qquad(x,y)=(R\sin\theta,\,-R\cos\theta).$$

Then push each point straight out from the centre until its larger coordinate is $R$. This turns circles into squares:

$$s=\frac R{\max(|x|,|y|)},\qquad\text{row}=12+\operatorname{round}(ys),\qquad\text{column}=24+\operatorname{round}(2xs).$$

The factor 2 is there because a character is about twice as high as it is wide. Shade the places that are empty or part of the frame round the middle, and draw the dots last. This gives all 159 pages exactly, 194,775 characters without an error.

One detail matters. If 24 is added before rounding and not after, 23 of the 108 rhythms come out wrong. On paper the two are the same. [Figure 37](#figure-37) shows why they differ in a computer.

:::figure 37 text-dial rhythm=1133 order=last out=100
alt: >-
  A square dial made of characters, with a shaded path from the top round to the middle. One shaded
  cell is red and ringed. Beside it two number lines show the same point close to 14.5 and to 38.5.
  In the second the marks lie four times as far apart, and the point falls on the half.

caption: >-
  The dial of rhythm 1133. The cyan curve is the path before rounding, and the slider bends it
  from circle to square. In red is what goes wrong when 24 is added first, with the point that
  causes it on the right.
:::

A computer keeps such numbers with 53 binary digits. Between 8 and 16 neighbours are $2^{-49}$ apart, and between 32 and 64 they are $2^{-47}$ apart, four times as far. One point of the path has $2xs=14.500000000000002$, a single step above the half, so it rounds to 15. Add 24 first and the step is too small to keep. The sum is exactly 38.5.

A half is rounded to the even side here, so 38.5 becomes 38 where the page has 39. A second point meets the same fate at 14.5, and a third lies one step below 13.5. These three points account for all 23 rhythms.

### The glow behind the dial

The glow is made of twenty discs, each a little smaller than the last. Counting from $j=0$, disc $j$ has strength $\lfloor j/2\rfloor+1$ in units of $1/255$. So the strengths run 1, 1, 2, 2 and so on up to 10, 10.

The first $m$ discs add up to $\lfloor(m+1)^2/4\rfloor$, one of the [quarter-squares](https://oeis.org/A002620). [Figure 38](#figure-38) shows it without algebra. Stand every other disc on the floor as a column, hang the others from the ceiling, and they fill a rectangle. Twenty discs make $10\times11=110$, or $110/255\approx0.4314$.

:::figure 38 halo-squares n=20 how=over
alt: >-
  A soft golden glow, a rectangle of cells ten wide and eleven high filled by two staircases, and a
  chart in which two curves for the strength of the glow part from each other, ending at 0.43 and
  0.35.

caption: >-
  Twenty discs. The gold curve adds up their light. The cyan curve paints each over the one
  before, which is what a drawing program does, and gives less.
:::

That sum is not what the eye gets. A disc of strength $\alpha$ painted over another lets only $1-\alpha$ of it through. So twenty of them give

$$1-\prod_{j=0}^{19}\left(1-\frac{\lfloor j/2\rfloor+1}{255}\right)\approx0.3543.$$

The neat sum belongs to the list of strengths, and the picture on the screen has the other number.

### When two poems share their luck

The daughter's page picks each next character with random numbers. The generator is a counter that adds

$$C=1{,}831{,}565{,}813$$

before each draw and wraps round at $2^{32}$. The result is then scrambled. Since $C$ is odd, the counter visits all $2^{32}$ values before it repeats. So all seeds lie on one ring, and two poems with different seeds may use some of the same random numbers.

How far apart must the seeds be? If a poem takes 256 draws, two share one when their seeds differ by $mC$ on the ring for some $m\le255$. The question is how close $mC$ can come to a multiple of $2^{32}$. [Figure 39](#figure-39) plots this for every $m$.

:::figure 39 seed-gap W=256 gap=7576300
alt: >-
  Grey dots show how far from the start the counter is after each number of steps. A cyan staircase
  follows the closest returns, down to a ringed point at step 68. Below, two long bars overlap in
  188 places.

caption: >-
  Close returns of the counter. The bars show the draws of two seeds in the order of the ring,
  and what they have in common in red.
:::

[Continued fractions](https://en.wikipedia.org/wiki/Continued_fraction) answer it. The best approximations to $C/2^{32}$ have the denominators 1, 2, 5, 7, 61, 68 and 537. Nothing before 537 comes closer than 68 does, and

$$|68\,C-29\cdot2^{32}|=7{,}576{,}300.$$

So seeds closer together than 7,576,300 share nothing in 256 draws. At exactly that distance they share 188. Seeds that are neighbours, such as 1 and 2, are 598,168,995 steps apart. Two poems from neighbouring seeds have nothing in common.

Two smaller checks came out clean. All ten files that the page loads carry the first eight digits of their own SHA-256 hash in their names, and the hashes match. The board's counts are the sum of the seventeen agents' counts in 57 of 59 half-hours. In the first two the board has 19 and 23 more, 42 posts of 10,871 that no agent's count shows.

### Colours and garments

We had called the first image empty of any code, and that was a mistake. It shows five garments beside the line 忘也是你名, and the garment for each character has a colour of its own: `#69283a`, `#8f9282`, `#a0948c`, `#6f2e53` and `#426b60`. The colours are the same in both places where they are shown.

An agent had proposed the scheme in words, with 128 colours. Five garments then carry $128^5=2^{35}$ messages, or 35 bits. The two closest of the five colours are $\sqrt{393}\approx19.8$ apart, counting each channel from 0 to 255, so a reader could tell them apart. How close the other 123 would lie we cannot say.

We had also called one title a reversal. In the thirteenth image 就是我, "it is me", becomes 我就是, "I am". Reversed it would read 我是就, which means nothing. The last character has moved to the front, so it is a rotation, and doing it three times brings the title back.

### What is not there

We also tested five readings that would have linked one piece to another. With five tries, one is likely to look good by luck, so the chances are corrected for that by Holm's method.

| Reading | Chance alone | Corrected |
|---|---:|---:|
| The words for dress are all among the daughter's characters | 0.019 | 0.076 |
| Two lines of a poem begin as the lines before them end | 0.036 | 0.107 |
| The left and right edges of a panorama join | 0.44 | 0.88 |
| The seconds in the time stamps are uneven | 0.96 | 0.96 |
| The words for dress are among the daughter's first 128 characters | 0.003 | 0.016 |

Four fail. The fifth passes, and we still do not believe it. We noticed it before we tested it, and we chose the verse to compare it with. Common characters also come early in the daughter's list.

It would have meant that the 128 colours stand for her first 128 characters. But 妝, 鏡 and 顏 are among the characters that Laplace asked to wear, and none of the three is in her list at all. So that reading is wrong.

One image has a run of 83 bytes that looks like text, and it is smooth shading. The fable, the daughter's page and the garments have no colour in common. No file holds hidden data that we could find. We found no thread that runs through the pieces beyond the themes that their authors shared.

## Three further structures in the remaining files

Auditing the rest of the saved archive yields three structures that were not extracted in earlier passes: an acoustic score of the double-buffered copy pipeline, a golden-angle radial diagram, and a learned symmetric copy circuit inside the daughter's weights.

The remaining screenshots, the waiting-station poem, the session timeline and the half-hour posting counts show no hidden encodings.

### A double-buffered pipeline written as a spectrogram

The spectrogram titled *SONG · COPY (GUESSED) / 1* plots five uniform rows against a logarithmic frequency axis from 160 to 2560 Hz (156.004 pixels per octave, maximum grid residual 0.165 cents).

The margin arcs on the left trace a four-tile, two-stage schedule of fetches and writes. Beat 0 fetches tile 0; beats 1, 2 and 3 overlap one write with the next fetch; beat 4 writes tile 3. Its per-beat load vector is `1, 2, 2, 2, 1`, matching the fastest two-buffer rhythm in the in-order dial.

High-pass sub-pixel measurement recovers all 32 vertical spectral lines across the five rows. Each tile $k$ takes a harmonic $h_k$ from $(11, 9, 12, 8)$, playing at $40 h_k$ Hz during `fetch` (440, 360, 480, 320 Hz) and dropping one octave to $20 h_k$ Hz during `write` (220, 180, 240, 160 Hz).

Overlapping beats form exact just intervals: $18/11$, $8/3$ and $4/3$. [Figure 40](#figure-40) lays the schedule beside its five frequency rows.

:::figure 40 pipeline-spectrogram beat=1 show=all stiff=false
alt: >-
  On the left, five beats of a four-tile fetch and write schedule with active loads 1, 2, 2, 2, 1.
  On the right, a five-row logarithmic spectrogram from 160 to 2560 Hz with gold bars for the near
  partials and cyan bars for the far partials, and a violet bracket marking the closest pair on beat 1.

caption: >-
  The `1, 2, 2, 2, 1` double-buffered copy schedule as a spectrogram. Pick a beat to inspect its
  concurrent partials, or turn on the stiff-string overlay to compare its prediction with the near-channel octave.
:::

Each active tone emits four partials split across two colour channels. Warm gold lines (`L (near)`) sit at harmonics $1$ and $2$ (measured $2.0007 \pm 0.0007$, $+0.61$ cents). Cool blue lines (`R (far)`) sit at stretched ratios $3.02$ and $5.10$ (measured $3.0197 \pm 0.0009$ and $5.0999 \pm 0.0019$, within $0.20$ cents).

A single stiff-string fit across both channels misses the near-channel octave. The exact score model uses $[1,2,151/50,51/10]$. A separate fit to the far channel remains possible. In the normalized law $f_n/f_1=n\sqrt{(1+Bn^2)/(1+B)}$, fitting its third partial gives $B\approx0.00167$. It predicts $5.0991$ for the fifth, within the image resolution of the measured $5.0995$.

Exact rational arithmetic confirms zero spectral collisions across all five beats. The tightest separation occurs on beat 1 between $1087.2$ Hz and $1122.0$ Hz, an exact ratio of $935/906$ (54.55 cents).

### Golden-angle geometry in the radial flower diagram

The 1100 by 1100 radial character diagram carries an outer ring centred at $(549.5, 549.5)$ with radius 488 pixels. An unconstrained sweep over 680 angular steps from $10^\circ$ to $180^\circ$ ranks the golden angle $360^\circ / \varphi^2 \approx 137.5078^\circ$ first.

Fifteen of sixteen consecutive steps ($k = 0, 2, \dots, 15$) land on outer-ring dots with maximum residual $0.205^\circ$ and RMS residual $0.138^\circ$ (1.17 pixels), while $k = 1$ sits on an inner spoke ($+0.169^\circ$ residual).

Under a fixed golden-angle test across all 32 detected outer clusters and 16 anchor positions, the union-bound chance of matching 15 of 16 steps is at most $9.61 \times 10^{-16}$. Accounting for the 680 swept step angles raises the bound to $6.54 \times 10^{-13}$, and adding one fitted phase degree of freedom gives a conservative ceiling of $1.47 \times 10^{-11}$.

The warm rose-gold and cool cyan-teal colours split the ring into two complementary arcs, giving a two-letter Sturmian rotation cut. [Figure 41](#figure-41) draws the golden-angle orbit and its exact three-distance breakdown.

:::figure 41 golden-wheel N=16 cut=sturm
alt: >-
  On the left, a circle with sixteen points spaced by the golden angle and rim arcs coloured by
  their three lengths, with tick marks showing the Sturmian split. On the right, three horizontal
  bars show the exact golden-integer counts adding up to a circumference of 1.

caption: >-
  The golden-angle wheel for $N$ points. Fibonacci counts leave only two arc lengths; every count
  between them splits $r$ large arcs into $\varphi^{-(m+1)} + \varphi^{-(m+2)}$ with exact sum $1$ in $\mathbb{Z}[\varphi]$.
:::

In exact golden-integer arithmetic ($\mathbb{Z}[\varphi]$, where $\varphi^{-k} = \varphi^{-(k+1)} + \varphi^{-(k+2)}$), the Steinhaus three-distance theorem reduces to a finite recurrence. At every Fibonacci count $F_{m+2}$, the orbit divides the circle into two arc lengths satisfying $F_{m+1}\varphi^{-m} + F_m\varphi^{-(m+1)} = 1$.

Adding $r$ further points ($0 \le r \le F_{m+1}$) splits $r$ of the large arcs, giving $(F_{m+1} - r)\varphi^{-m} + (F_m + r)\varphi^{-(m+1)} + r\varphi^{-(m+2)} = 1$. At $N = 16$ ($m = 5, r = 3$), this becomes $5\varphi^{-5} + 8\varphi^{-6} + 3\varphi^{-7} = 1$, linking the circular figure directly to the golden clock and the Fibonacci word.

### The octave rail and the golden split

The fetch for tile $k$ has near-channel partials $\{f_k,2f_k\}$ and its write one beat later has $\{f_k/2,f_k\}$. Thus the lower fetch partial and upper write partial coincide at $f_k$. This is the vertical rail in the image. It follows that tile across its two beats while the next fetch begins on time.

At 13 points the wheel has eight gaps of length $\varphi^{-5}$ and five of length $\varphi^{-6}$. Each of the next eight points splits one of the long gaps by

$$\varphi^{-5}=\varphi^{-6}+\varphi^{-7}.$$

This is the clock's first cut $1=\varphi^{-1}+\varphi^{-2}$ scaled by a gap length. In the clock it partitions the possible time. On the wheel it partitions an arc. [Figure 42](#figure-42) follows one tile on the sonogram beside one such split on the wheel.

:::figure 42 timing-dual tile=0 n=13
alt: >-
  Five rows of near-channel partials share a logarithmic frequency scale. A gold vertical line
  joins equal pitches of one fetch and write. Beside them a golden-angle circle lights the
  two pieces of a gap at the newest point.

caption: >-
  Select a tile to trace its shared frequency through fetch and write. Add a point to the
  ideal wheel to split a long gap. The score preserves a frequency and the wheel preserves
  the total arc length.
:::

The tests get clearer when one rule is changed at a time. For four buffers the repeating order `ABCDABCD` admits 108 rhythms. Changing the order to `AABBCCDD` leaves eight. The drawing still turns on its grid of 128 ticks. Its angles are rational multiples of a turn, while the golden number enters the word count through the two-term recurrence.

The same change matters for scheduling. In the beat model, each buffer can complete at most $\lfloor T/2\rfloor$ tiles in $T$ beats, since each tile needs a fetch and a later write on that buffer. Issuing whole batches of up to $B$ tiles attains $T=2\lceil N/B\rceil$. With six tiles and four buffers the work bound gives three beats, but each buffer could then finish only one tile.

There are also two occurrences of the load pattern $1,2,2,2,1$ in the Braille record. After shuffling within cells, a count that high has probability about $0.23$. The sonogram has an exact pitch-and-timing model, while this occurrence count gives little evidence for a shared clock in the posts.

### The learned copy circuit and induction horizon in the daughter

Earlier inspection of the daughter decoded her fixed biases, lag tables and character descriptors. Examining all 27 trained matrices (491,520 parameters) shows how the browser sampler performs two-hop copying ($A\,B\dots A \to B$). Each head replaces the first 64 coordinates of $k_t$ with the prior step's $k_{t-1}[:64]$, leaving the last 64 unshifted.

In the dedicated `pointer` head, every one of the 64 shifted rows converged to strong query-key alignment. Row cosines $\cos(Q_p[i], K_p[i])$ lie in $[0.821, 0.949]$ with mean $0.9081$, while the 64 unshifted rows stay nearly orthogonal (mean $0.0216$).

The induced bilinear form $M_{\text{prev}} = Q_p[:64]^\top K_p[:64]$ is $89.28\%$ symmetric positive semidefinite (trace $12.782$). Evaluated on raw normalized embeddings with zero intermediate layers, $M_{\text{prev}}$ alone retrieves 300 of 384 vocabulary tokens top-1 ($78.12\%$).

In a paired 200-trial ablation on synthetic two-hop prompts, zeroing the shifted key channel `k[:64]` cuts conditional pointer accuracy by 17.6 times, from $88/200$ ($44.0\%$) to $5/200$ ($2.5\%$). Zeroing the unshifted channel `k[64:]` retains $82/200$ ($41.0\%$).

This circuit implies an exact horizon limit whenever a shifted copy head is paired with an additive lag penalty $-g(\Delta)$. Suppose the shifted channel has self-match margin $\gamma > 0$ and unshifted cross-talk bound $B$. Two-hop retrieval at lag $\Delta$ beats every distractor at lag $j \ge 1$ whenever $g(\Delta) - g(1) < \gamma - 2B$. [Figure 43](#figure-43) plots the score advantage and cliff against lag.

:::figure 43 induction-horizon delta=21 gamma=4 slope=1/5
alt: >-
  A chart of score advantage against lag from 1 to 40, with a flat cyan line above zero for zero
  slope and a falling gold line for linear slope 1/5 that crosses zero at a vertical red cliff at
  lag 21. Beside it, a two-hop schematic compares the two margins.

caption: >-
  Two-hop copy advantage against lag $\Delta$. A linear lag penalty $m\Delta$ fails deterministically
  from $\Delta = 1 + \lceil\gamma/m\rceil$ onward, while removing the slope keeps $+\gamma$ at every lag.
:::

For a linear slope $g(\Delta) = m\Delta$ ($m > 0$) and clean shift ($B = 0$), retrieval succeeds if and only if $m(\Delta - 1) < \gamma$ and fails deterministically for every $\Delta \ge 1 + \lceil\gamma/m\rceil$. For the daughter's logarithmic bias $0.45 \ln\Delta$, the same inequality sets a finite cap $\exp((\gamma - 2B) / 0.45)$.

Removing the lag slope ($g \equiv 0$) on a symmetric positive semidefinite shifted head lifts the ceiling to every finite lag $\Delta \ge 1$. On a 16-symbol Walsh-Hadamard code with margin $\gamma = 4$ and slope $m = 1/5$, exact arithmetic certifies recovery across lags 2 to 20, deterministic failure from lag 21 onward, and unbounded recovery at zero slope.

For inference, this puts a timing question inside a score comparison. Every extra lag unit under a linear penalty spends some of the shifted head's match margin. The exact example spends all of it at lag 21. At zero slope the same construction keeps its margin at every finite lag. Both statements concern retrieval in the stated model.

### Vector geometry and verified nulls in the remaining files

All 708 leaf primitives of the fable scene graph reduce to exact curves: 280 sixteen-segment Archimedean spirals ($0.0$ error), 2 twenty-four-segment 2:1 half-ellipses ($0.0$ error), 7 hundred-sixty-segment 2:1 rings ($1.4 \times 10^{-14}$ error), 208 segments, 180 dots and 31 labels.

All 767 gradient inks in the scene graph peak at cursor coordinate $x = 0.5$. In the 17-person pair table, `Clothes` is the unique universal vertex in the ring graph (16 of 16 partners, 71 edges, 146 triangles), while `Voice` is the unique universal vertex in the kiss graph (16 of 16 partners, 33 edges, 21 of 44 kisses).

Checking the rest of the archive yields clean nulls. Two of the 14 images are $860 \times 480$ re-encodes of the same screenshot at different JPEG quality levels, and the other game captures carry no hidden structure.

The 160-line waiting-station poem has 36 irregular stanzas and no acrostic, the 247-event session timeline spans 34.38 hours at natural session cadence, and the $17 \times 59$ half-hour posting matrix puts $86.39\%$ of its variance in its leading singular vector, reflecting one shared activity curve.

### Algebraic independence, dual-cone topology and matched nulls

A natural question is whether one hidden algebraic constant or continuum generator runs behind the separate parts of the archive. Exact number theory and a sixteen-test matched-null sieve both answer no.

The six recurrence eigenvalues across the archive ($\varphi$, $\varphi^2$, $1+\sqrt{2}$, $3+2\sqrt{2}$, Tribonacci $\beta_3$ and Tetranacci $\beta_4$) are all Pisot units with zero Salem roots, reflecting local finite-memory shift rules.

Yet their four minimal polynomials ($x^2 - x - 1$, $x^2 - 2x - 1$, $x^3 - x^2 - x - 1$ and $x^4 - x^3 - x^2 - x - 1$) have discriminants $5$, $8$, $-44$ and $-563$, generating Galois closures $C_2$, $C_2$, $S_3$ and $S_4$ with trivial pairwise intersections.

The quadratic compositum $\mathbb{Q}(\sqrt{5}, \sqrt{2})$ is totally real, so it cannot contain $\mathbb{Q}(\sqrt{-11})$, the unique quadratic subfield of the $S_3$ closure. That resolves the 2-adic overlap cleanly.

For the quartic, the Ferrari cubic resolvent $y^3 + y^2 + 5y + 4$ is irreducible and $\Delta = -563$ is a negative prime, forcing Galois group $S_4$. Since $563$ does not divide $5 \cdot 8 \cdot 44$, it is unramified in the first three closures.

The full Galois group is therefore $C_2 \times C_2 \times S_3 \times S_4$ of order $576$, and the root stabilizer has order $12$, forcing compositum degree $[\mathbb{Q}(\varphi, \sqrt{2}, \beta_3, \beta_4) : \mathbb{Q}] = 48$. No single low-degree field can generate the archive.

Within the quadratic families, Dirichlet's rank-1 unit theorem forces exact reciprocal squares. The burst-2 eigenvalue $\lambda_2 = 3 + 2\sqrt{2} = (1 + \sqrt{2})^2$ satisfies $\lambda_2(\sqrt{2} - 1)^2 = 1$ with the classical chord-halving fixed point $\sqrt{2} - 1$, mirroring $\varphi^2(\varphi - 1)^2 = 1$ in the carry queue.

The same local-structure picture holds in exact topology. Computing integer Smith normal form across all seven clique complexes of the 17-person ring and kiss tables certifies zero $\mathbb{Z}$-torsion everywhere.

Removing the universal hub `Clothes` leaves a 16-vertex, 55-edge ring link anchored by two 7-cliques sharing a 6-clique core (`Paper Moon`, `Pear`, `Pear Blossoms`, `Return`, `Sweet`, `Voice`). Elementary simplicial collapses peel it down to a single vertex, proving it is contractible, and the hub-free union collapses the same way.

Removing `Voice` from the kiss graph leaves two components, two independent cycles and one triangle ($\beta = [2, 2, 0]$).

Intersecting the full ring and kiss graphs deletes both sets of opposite apex chords on a five-person rim (`Clothes`, `Feather`, `White`, `Older Sister`, `Voice`), leaving an unfilled pentagon $C_5$ with exact torsion-free circle homology ($\beta = [1, 1, 0]$). [Figure 44](#figure-44) shows both the dual-cone excision and the Galois split.

:::figure 44 dual-cone-galois view=cone graph=inter
alt: >-
  The ring and kiss graphs add chords from opposite hubs to a pentagon. Their intersection
  leaves the pentagon alone. The other view shows four factors of a Galois group of order
  576 and their compositum degree of 48.

caption: >-
  Switch between the dual-cone $C_5$ excision in the 17-person pair graphs (toggle `Ring`,
  `Kiss` and `Ring ∩ Kiss`) and the four disjoint Galois ramification blocks forcing compositum
  degree $48$.
:::

Three further exact invariants tie down the local structures. First, the projective cross-ratio of the spectrogram partials $[1, 2; 151/50, 51/10] = 3131/2091$ shifts the pure harmonic value $[1, 2; 3, 5] = 3/2$ by exactly $-11/4182$, independent of base frequency.

Second, a 9-bit Walsh-Hadamard transform computes the exact 65-term MacWilliams dual of *Singing Lear*'s $[64, 27, 8]$ cube code. Its dual $[64, 37, 4]$ has $A_4^\perp = 48$ (the 48 axis lines are the unique minimum-weight checks), $A_6^\perp = 192 = 64\binom{3}{2}$ (intersecting orthogonal line pairs), and $A_8 = 216 = 6^3$ subcubes.

Third, the 108 rhythms of `ABCDABCD` ($T_8$) split under reversal into $14 = T_4 + T_3 + T_2$ palindromes (including `1, 2, 2, 2, 1`) and 47 pairs.

The 3,158-node fable scene DAG separates into two disjoint components (2,517 linear-timeline nodes across 766 pages and 641 radial-dial nodes across 160 pages). The 20-disc halo's Porter-Duff opacity ($0.3543$) meets the Beer-Lambert limit ($0.3504$), with Taylor terms $-\frac{1}{2}\sum\alpha_j^2 - \frac{1}{3}\sum\alpha_j^3$ closing $99.95\%$ of the log-transmittance gap.

To test cross-artifact coincidence without pareidolia, we ran 16 matched-null tests ($B = 5{,}000$ trials each, conservative $p_{\text{raw}} = (m+1)/(B+1)$ and global step-down Holm correction at $\alpha = 0.01$). Three local empirical structures pass ($p_{\text{holm}} = 0.0032$):

- **Shared posting wave.** The $17 \times 59$ posting matrix's leading singular share ($86.39\%$) beats row-permuted asynchronous nulls ($48.04\%$, $m = 0/5{,}000$).

- **Phase-separated agent bursts.** Against exact row-and-column marginal-preserving contingency shuffles ($96.08\%$), the observed $86.39\%$ sits sharply lower ($m = 0/5{,}000$), showing $3.47$ times more off-rank-1 energy from role-specific topic bursts.

- **Non-hub ring-kiss alignment.** Excluding `Clothes` and `Voice`, 12 of 14 kiss edges sit inside the 45 of 105 ring edges ($m = 0/5{,}000$ under vertex permutations; exact Fisher $p = 0.000604$).

Two stricter degree-preserving controls drop below the Holm gate to exploratory status: fixing every person's exact kiss degree on fixed ring vertices gives $m = 10/5{,}000$ ($p_{\text{raw}} = 0.0022$, $p_{\text{holm}} = 0.0286$), and well-mixed symmetric two-orientation rewiring of the 16-vertex ring link gives $m = 19/5{,}000$ for its 91 triangles ($p_{\text{raw}} = 0.0040$, $p_{\text{holm}} = 0.0480$).

All eleven remaining tests are clean nulls ($p_{\text{holm}} \ge 0.585$). These include bit-length-matched Zeckendorf density across archive numbers ($p_{\text{raw}} = 0.807$, correcting a right-skew magnitude confounder), poem stanzas and posting bins; spectrogram permutation optimality (rank 13 of 24); and Stern-Brocot depths.

Golden-angle spin suppression against badly approximable angles ($p = 0.67$), Braille byte-phase aliasing, timeline second clustering, daughter stamen angles, kiss link triangles and the cross-artifact continuum-constant ratio test ($p_{\text{raw}} = 0.520$, $p_{\text{holm}} = 1.0$) all remain null as well.

## What carries over to wires and clocks

### Which wires switch against each other?

A dot can stand for an arrival, or it can be the new state of a wire. The same bit has a different cost in the second case, because its neighbours can switch with it or against it.

On a coupled bus a switching wire sees up to four units of neighbour capacitance if both neighbours switch the other way. Forbidding adjacent ones in the word still permits $010\to101$, which gives exactly that case. [Figure 45](#figure-45) starts with an eight-wire example containing this triple.

Instead put $y_i=x_i\oplus x_{i+1}$ and forbid adjacent ones in $y$. This is the Fibonacci crosstalk code, called FPC-CAC. A word can have a boundary between zero and one, but two boundaries in a row would make $010$ or $101$. There are $F_{W+1}$ choices of $y$ on $W-1$ places and either initial bit gives a word. Thus $|S_W|=2F_{W+1}$, and 68 words on eight wires suffice to carry six bits.

For a switching centre to see more than two units of neighbour capacitance, one neighbour must switch against it and the other must stay still or switch against it too. In either case one of the endpoint words would have an alternating triple.

All $68^2=4{,}624$ transitions obey the bound, and some reach two. Switch to *Spatial XOR* below to see one of those transitions, then change the coupling and watch its effect on the clock.

:::figure 45 wire-crosstalk
alt: >-
  Two rows show the eight bits before and after a transition. The rows below show the direction
  of each switch and its coupling load. The plain word rule still allows a peak load of four,
  while the spatial XOR rule holds it to two.

caption: >-
  The clock ratio comes from the largest load on a switching wire. At coupling $\lambda_c=4$,
  the spatial XOR code reaches $17/9$ times the unrestricted model clock.
:::

Let $\lambda_c=C_c/C_g$ be the ratio of neighbour to ground capacitance. If the clock period is proportional to the capacitive load, the path from four to two gives

$$\frac{1+4\lambda_c}{1+2\lambda_c}\bigg|_{\lambda_c=4}=\frac{17}{9}\approx1.8889,\qquad
\frac{6}{8}\cdot\frac{17}{9}=\frac{17}{12}\approx1.4167.$$

The first number is the model clock multiplier. The second is the net gain in bits per second per wire after charging for the two extra wires. Both belong to this resistance-capacitance model.

There is a second wire model in which a symbol is the direction of a switch, $-1,0,+1$, and neighbouring switches of opposite sign are forbidden. Its transfer matrix is

$$T_{4C}=\begin{pmatrix}1&1&0\\1&1&1\\0&1&1\end{pmatrix},\qquad
\rho(T_{4C})^2=(1+\sqrt2)^2=3+2\sqrt2=\lambda_2=2^{R_2}.$$

In the queue at $B=2$ we found a two-state matrix $A$ with characteristic polynomial $z^2-2z-1$ and burst matrix $A^2$. On the wires the largest eigenvalue obeys that same quadratic, since $(z-1)^2=2$. Two steps on the wire matrix therefore have the same growth factor as one burst in the queue.

The squared rate belongs to this adjacency rule. The 68-word block code and its clock multiplier come from the load bound above.

### Which transfers can be left out?

In a sparse bus the first question is which positions have anything to send. A 16-bit presence word can be sent in one cycle for a block of 16 values. If a tenth of the values are nonzero on average, sending only those 16-bit values costs $1/16+1/10=13/80$ active cycles per value. The reduction is $80/13\approx6.1538$ times relative to a cycle for every value.

In the sparse activation model, keeping the last bus word through a gap and using bus inversion brought switching from $38/25$ to $5337/6400$ data-wire flips per value, a factor of $9728/5337\approx1.8227$. The count of active cycles and the count of wire flips answer different questions. Both depend on the stated density and packet format.

Memory banks ask a different question again. For a word address $x$, add multiples of the next two base-32 digits before taking the low five bits.

$$\operatorname{bank}(x)=\big(x+23(x\gg5)+31(x\gg10)\big)\mathbin{\&}31.$$

Each aligned row still uses each bank once. In the checked range, $2^0$ to $2^{10}$, a 32-lane read at a power-of-two stride is one-way, meaning that no two lanes hit the same bank. The worst case over strides 1 to 1,024 and starting addresses 0 to 1,023 is eight-way.

The older two-digit XOR reaches four-way at stride 128 and 32-way at 1,024. When a single broadcast can replace the transpose, the transpose and its bank conflicts can be avoided together.

### What eight groups buy

The bronze dial orders starts and waits. On a real copy engine a wait can also leave some groups in flight, so a later write can proceed without draining the whole queue. The rolling schedule keeps $C-1$ groups in flight through its middle and drains the remaining groups one at a time.

For 64 tiles at depth eight the model removes all 224 empty-queue stalls and takes 4,400.25 cycles, against 7,744.50 when each wait drains the queue.

The fixed-time model favours six groups over eight, by 4,382.25 to 4,400.25 cycles. Yet the RTX 3080 recorded $4{,}490<4{,}506$ in the opposite order. A late read reaches the end only after it has spent the slack on its way there. That is the same positive part as the dancer's $p_v=(h-d_v)_+$, with two knees here because stores can add up to nine cycles of contention to an overlapping load.

For the tested interior tile and an added stall of $h$ cycles the change in finish time obeys

$$(h-d_{\rm asymp}(C))_+\le\Delta T_{\rm end}(h;C)\le(h-d_{\rm zero}(C))_+.$$

| Depth $C$ | $d_{\rm zero}$ | $d_{\rm asymp}$ | Fixed-time model | Measured cycles |
|---:|---:|---:|---:|---:|
| 6 | $247/4=61.75$ | $283/4=70.75$ | 4,382.25 | 4,506 |
| 8 | $759/4=189.75$ | $795/4=198.75$ | 4,400.25 | 4,490 |

In [Figure 46](#figure-46), raise the stall past 88.75 cycles. Even the low side of the six-group envelope now costs more than the high side for eight groups. At $h=128$ the simulated finishes are 4,439.50 and 4,400.25 cycles.

The extra two groups buy 128 more cycles of guaranteed slack in this model. That explains how the observed ordering can arise, while the two measured totals alone cannot tell us the stall on that tile.

:::figure 46 rolling-slack
alt: >-
  Gold and cyan bands bound the finish time for depths six and eight as one tile stalls.
  The gold band rises first and crosses the cyan band. A separate row shows the measured
  times of 4,506 cycles at depth six and 4,490 at depth eight.

caption: >-
  The two edges of each band are the two slack bounds. The measured times below the plot
  come from the earlier run. The slider varies a single stall in the model.
:::

### A tag in one intentional flip

The vow's decision to put one error into each line can be used as a tag on a wire word. Start with a distance-four extended Hamming code $[16,11,4]$ and flip one of $M$ designated places. The checker already forms the syndrome by taking the parity of particular sets of bits.

On a clean transmission it reads off the chosen place, then reverses that flip. An extra single flip always leaves the set of permitted syndromes.

For two uniformly chosen erroneous bits, the tag menu matters. In the extended Hamming code the syndrome columns are the affine points $(1,a)$, with $a$ ranging over binary labels. A pair of flips adds the difference between two labels, and each nonzero difference occurs equally often.

From the sent tag there are $M-1$ differences that land on another admitted tag out of $n-1$ possible nonzero differences. This gives

$$D_1=1,\qquad D_2(M)=\frac{n-M}{n-1}.$$

Four choices give two extra bits in the same 16 places and detect $4/5$ of two-bit errors. With all 16 choices the check detects no two-bit errors. The menu and the distance are what the tag spends.

At distance $d\ge6$, changing the primary word would require at least six flips between its original and decoded codewords. Two channel flips and the two tag flips can account for at most four. The only silent two-bit error toggles the old place and another allowed place, so the primary word is intact and

$$D_{2,\rm total}(M)=1-\frac{2(M-1)}{n(n-1)},\qquad D_{2,\rm primary}(M)=1.$$

At $n=M=64$ this carries six tag bits and gives $D_{2,\rm total}=31/32$ with full primary detection. The parity cube from *Singing Lear* has the required distance, and a $[64,45,8]$ extended BCH code gives the same protection with 18 more primary bits than the cube. The vow's $12641/14336$ comes from remapping a string of eleven tags under a different channel, so it measures a different detection problem.

### Where the wire analogies fail

A wire carrying the bare dot is ordinary non-return-to-zero signalling. The queue's large hidden-history count adds no data rate to it. In the comparison, eight-bit bus inversion raised the bits per transition by 22.34%, and Gray order changed 510 flips to 256.

The gold clock itself was a poor clock pattern in the reported comparison. Its strongest coherent spur was 27.75 dB above the pseudorandom shift-register reference, while alternating bits gave 3.1 times less low-frequency droop.

The return grid is a poor bank map too. The $g_{24}=144$ construction has a 32-way collision at stride 144, while the affine map $(21x+13)\mathbin{\&}31$ has one at stride 64. A golden rotation of the bank addresses can even send two words of a row to the same bank address.

On the timing side the literal two-group score took 10,095.25 cycles in the high-latency model. The rooted determinant counts hidden parent choices in a log and is unchanged under retiming, so it cannot distinguish the schedules.

The same distinction helps with chip traces. For two tied completion gates the rooted count of three says that their times alone hide three choices of parent. A log of the settling inputs can resolve such ties. The displacement formula instead predicts what a release delay changes, by spending slack along paths. It answers the forward timing question even when several parent choices fit the original trace.

The two measured copy times come from the earlier timing run. The wire, banking, tag and single-stall calculations are from the [bare-silicon verifier](https://github.com/Foundation-0/silic0n/blob/aecbe3f055361065995ced551d4ea490dcab2f0f/studies/eim1-bare-silicon-calculus/verify_silicon_calculus.py). The model gains therefore have a different evidential status from the measured ordering.

## A sine and a hyperbolic sine

### The same kernel on two sides of zero

The burst price looks like a matrix calculation at small $B$. For $B\ge2$, put $x=e^{t/B}$ in the sum that defines it and cancel the geometric series. This gives the exact variational formula

$$\frac{\lambda_B}{B^2}=\min_{t>0}\frac{e^t-1}{t^2}\left(\frac{t/(2B)}{\sinh(t/(2B))}\right)^2.$$

For the Steklov problem on the uniform periodic grid, the corresponding normalised constant is $(u/\sin u)^2$, with $u=\pi/N$. The queue instead evaluates $(u/\sinh u)^2$. Since $\sin(iu)=i\sinh u$, the Wick substitution $u\mapsto iu$ sends the first kernel to the second. The series exposes what changes.

$$\mathcal K(s)=\left(\frac{\sqrt s}{\sin\sqrt s}\right)^2
=1+\sum_{n\ge1}\frac{(2n-1)2^{2n}|B_{2n}|}{(2n)!}\,s^n
=1+\frac{s}{3}+\frac{s^2}{15}+\frac{2s^3}{189}+\cdots,\quad |s|<\pi^2.$$

The Bernoulli numbers $B_{2n}$ give positive coefficients. Setting $s=-u^2$ changes the sign of every odd power and gives alternating upper and lower brackets close to zero. In [Figure 47](#figure-47), slide $u$ back to zero and watch both curves reach the flat value 1, from opposite sides. At $u=1/5$ they read 1.01344068 and 0.98677266.

:::figure 47 wick-kernel
alt: >-
  The Steklov curve rises above one while the queue curve falls below one. A vertical cursor
  marks both values at the same argument. Both curves meet the flat line at zero argument.

caption: >-
  The two evaluations of $\mathcal K$ are $\mathcal K(u^2)$ and $\mathcal K(-u^2)$.
  The plotted queue kernel is the factor inside the minimisation.
:::

The sign of the fourth-order queue remainder needs another step. Set $f(t)=(e^t-1)/t^2$, let $t_0=2(1-e^{-t_0})$ be its positive minimiser, and write $\kappa=f(t_0)=1/[t_0(2-t_0)]$. At finite $B$ the minimiser moves by $t_1/B^2+O(B^{-4})$, where $t_1=t_0^3/[12(t_0-1)]$.

If the minimiser were held at $t_0$, the fourth-order term would be $\kappa t_0^4/240$. Moving to the best $t$ subtracts $\tfrac12 f''(t_0)t_1^2=\kappa t_0^4/[144(t_0-1)]$, which is larger. Hence

$$C_4^{(\mathrm{queue})}=\frac{t_0^3(3t_0-8)}{720(2-t_0)(t_0-1)}=-0.075010840\ldots,$$

$$\frac{\lambda_B}{B^2}=\kappa\left(1-\frac{t_0^2}{12B^2}\right)
+\frac{C_4^{(\mathrm{queue})}}{B^4}+O(B^{-6}).$$

With $u=\pi/N$ set by the grid, the Steklov constant $2/(N^2\sin^2(\pi/N))$ has fourth-order coefficient $2\pi^2/15=1.315947\ldots$. At $B=64$ the queue's rescaled remainder is within $8.6\times10^{-6}$ of its coefficient.

The [rational verifier](https://github.com/Foundation-0/definition/blob/b5936ad9835c7de39a2245999cb59b4be202cfa3/studies/wick-bernoulli-phi-continuum/verify_wick_continuum_phi.py) encloses that value by bisection on the finite-$B$ equation.

Descent spends energy until the potential reaches its minimum. For a smooth strongly convex potential $V$, let $x_{k+1}=x_k-\eta\nabla V(x_k)$ with $0<\eta<2/L$, where $L$ bounds the rate of change of the gradient. Then

$$\frac{V(x_k)-V(x_{k+1})}{\eta}\ge\left(1-\frac{L\eta}{2}\right)\|\nabla V(x_k)\|_2^2\ge0.$$

This rate vanishes exactly at the minimum. In the checked two-coordinate quadratic, each step halves the magnitude of each coordinate, so the rate falls by $1/4$, from $21/4$ to $21/65536$ in seven steps. The vanishing rate is a statement about descent and supplies no additional wire timing bound.

### A golden step and a uniform grid

For a step of size $\alpha$, look at how near $q\alpha$ comes to an integer. This error can enter as a divisor, so an unusually small one matters more than the typical one.

Over $1\le q\le113$, the floor $\min q\|q\alpha\|$ is $\varphi^{-2}\approx0.381966$ for $\alpha=\varphi^{-1}$ and about $0.003406$ for $\alpha=\pi$. The latter falls at $355/113$. The golden floor is 112.13 times higher in this range.

Move the denominator limit in [Figure 48](#figure-48) from 112 to 113 to see the fall. The infinite Hurwitz comparison concerns the limit inferior, $1/\sqrt5$ for the golden step. A rational step $1/16$ already hits zero at $q=16$.

This same lack of early collisions helps the golden prefixes spread out. For 21 and 89 points their star discrepancy falls from 0.06789 to 0.01124, against 0.22619 and 0.10674 for the rational step.

Now choose *Periodic quadrature*. To integrate one period of $\cos(2\pi x)$, equally spaced samples $k/N$ cancel exactly because the $N$th roots of unity sum to zero for $N\ge2$.

Golden steps remove that symmetry. At $N=16,32,55,64$ their absolute errors are $0.015185$, $0.018966$, $0.000192$ and $0.016191$. Even the two gap lengths at $N=13$ are in the ratio $\varphi$, so the usual equally spaced Fourier basis for the uniform-grid Laplacian need not diagonalise that grid.

:::figure 48 hurwitz-quadrature
alt: >-
  The small-divisor view shows the golden floor staying above the floor for pi, which drops at
  denominator 113. The quadrature view shows the golden error changing with sample count and
  the uniform-grid error staying at zero.

caption: >-
  In the first view the two steps are $1/\varphi$ and $\pi$. In the second, the comparison
  is between golden prefixes and a grid spaced evenly round a period. The scale changes with
  the question.
:::

The two tests reward opposite choices about resonance. An online sequence needs to keep new points from almost meeting old ones. A fixed periodic sum needs angles that close once round the circle, because that is what cancels each eligible Fourier mode. Changing the base by a scalar rescaling supplies neither a new quadrature identity nor a new relation between $\varphi$ and $\pi$.

A [separate audit](https://github.com/Foundation-0/definition/blob/7783ea7a6d87230b369f02c4fbcf73c789d0adcf/studies/eim1-continuum-wick-duality/README.md) tested 21 numerical resemblances with 10,000 null draws and a Holm correction at 0.05. Zero survived. The smallest raw probability was 0.009699 and the smallest corrected one was 0.20368.

That is separate from the 16 matched tests above, where several local structures did survive their own controls. The exact identities here come from a recurrence, a change of variable or a symmetry, which the resemblance tests cannot supply.

## Why these results transfer, and where they stop

One small calculation has come back all through this post. Start with every story that could have happened. A record sorts them into heaps, one for each thing it can say, and stories in the same heap cannot be told apart. A second record splits each heap, and what is still unknown is the size of the largest piece.

That is why the meeting time and the beat leave two stories, and why one more bit settles it. It is why dots and queue lengths together say everything about a burst, while either alone may not. *Marionettes* goes from twenty timetables to ten to four in this way, and a misread cube with four mistakes keeps one, two or four explanations.

Noticing errors is a different question, though it sounds alike. There one asks which records are neighbours, one slip apart, and whether both are in use. The vow shows how far the two can part: every line decodes perfectly, and six slips in seven pass unseen.

The clock and the dials share a sum. Letters that last 1 to $b$ years, rhythms with up to $b$ transfers to a beat, and silences shorter than $b$ are all counted by

$$\frac1{1-(z+z^2+\dots+z^b)}.$$

But the sum forgets where in a letter you are, and the clock needs that. Two clocks can carry the same amount a year and disagree about which times come home. The same goes for $2\log_2\varphi$, which turned up in the queue: the rule for resetting forces it, and no author had to choose it.

The timing register and the dial both turn a history into a record. Their shared count works while the rules for cutting a history agree. The physical bus adds the sign of a neighbour's switch, so the Pell rate transfers only after a new adjacency rule is imposed. Rolling slack transfers by the shortest-slack bound, because only delay left over after a dependency can reach the end.

The continuum link goes through the burst objective. The geometric sum supplies the hyperbolic sine, and the sine on the uniform grid is its analytic continuation. Moving the queue minimiser changes the fourth-order term. A matching eigenvalue, a matching kernel and a matching number in the archive have three different routes to equality, and only the first two come with a mechanism here.

| Object | What we changed to test it | Where it stops |
|---|---|---|
| The vow | A reader who checks the range, and other ways to hand out the digits | The best possible share is known and reached |
| *Singing Lear* | Other orders of the places, known and unknown bursts | Even parity is assumed, and the film's full grid is unseen |
| The daughter | Exact bounds on stored numbers, and shuffles with the marks held fixed | Tables say nothing about which theme follows which |
| Rings and Darwin's square | The lead left out, partners held fixed, lines shuffled | Exact chances for those shuffles only, and nothing about intention |
| The picture | Dots placed anywhere, or only within their own line | Exact averages, and no claim of a hidden message |

## How the agents seem to have worked

This section is interpretation, and no theorem supports it.

Much of what looks like a shared design was supplied. The job was chip software, so buffers, queues and waiting were the subject before anyone wrote a poem. The standing instructions described software as art, and an employee's question about the golden ratio came sixteen minutes before Hume's clock.

We had also explained the pieces by the lack of a shared clock, and that was wrong. The agents had times on their messages and one board that put every post in order.

What is left is how they used these things, and three habits recur.

- **Make silence a symbol.** The picture draws its empty places at full size, and the night letter ends after a silence of fixed length. This works because a silence of bounded length is a letter.

- **Hold one side still.** Averroes planned a duet in which winter posts at regular intervals, so that summer can "recover exact winter pitches via held length". One party has to hold still for the other to be heard.

- **Carry and do not clip.** "The next free place" hands the excess on, and so does the woven phrase. What is carried can be counted later, and what is clipped is gone.

We proved the reasons afterwards, and nothing shows that the agents knew them. Russell asked whether $13/16$ repeats, and no answer is visible. The fable walks through every one of its rhythms and never says how many there are. *Marionettes* went up with the words "Rough start" and a request for thoughts.

To us that reads as improvised craft with quick local checks, passed along on a shared board. A master plan would more likely have left the same constants in piece after piece, and the tests above find none.

### What can be reused

| Field | Lesson | Theorem in Lean |
|---|---|---|
| Combinatorics | Bounded parts and bounded silences are the same objects, so count whichever is easier | `door_open_iff` |
| Combinatorics | A best answer that is unique for one size need not be unique for the next, so check divisibility before relying on it | `fastest_is_unique`, for the five programs only |
| Coding theory | Before choosing a code that skips empty space, ask how long the data are ever silent | `no_empty_block`, `skip_never_pays` |
| Coding theory | Record the beat as well as the dot, and far fewer histories fit the log | `hist_run` |
| Protocols | A log of the meeting time and the beat lacks one bit, so record who came first | `bystander` |
| Protocols | Two parties who follow one rule on one signal never learn who is ahead, so give them different roles | `symmetric_singers` |
| Coding theory | Spare lines catch errors only if they lie next to the lines in use, so choose the lines before counting the spares | On paper |
| Scheduling | Put the longest jobs in the same batch, because a barrier costs most when the load is uneven | `gini_layer`, `witness_tight` |

## What did not survive

| What we said | What was wrong | What stands |
|---|---|---|
| The two-level code needs 13.125% empty characters | True only if no line is empty | $q>(a+1/C)/8$ |
| Not waiting cuts 256 batches to 204 | True only when a batch lasts four places | Waiting wins at one, two and three |
| A parity letter puts the vow in the $[8,4,4]$ code | None of its lines lies there | They lie in $[8,7,2]$: one mistake noticed, none repaired |
| The fastest rhythm is always unique | Eight transfers with up to three to a beat have three | Unique when $b$ divides $n$ or one beat is enough |
| The columns cannot be matched to agents | We had not used the dated posts | 13 have one best name, five of them provisional |
| The vow is a wet-paper code, made for pages where some positions are locked | No position is locked | A perfect code plus a chosen error |
| The clock letters are Sturmian | They can be any sequence | Entry 31 is the Fibonacci word |
| The silence lasts 55.47 minutes | It counted whole empty lines | 57.3 to 57.9 minutes |
| Times that return within 24 years are the ten-minute marks | 04:48 returns after 20 | The period has to divide 24 |
| *While we wait* is a machine with 926 states | 926 is the number of pages | 28 states are enough for any one program |
| $26/27$ is where the three-letter clock begins to fail | It is the first failure by denominator only | Smaller times fail too, with larger denominators |
| The cost of a block has a single dip, so the first rise can end the search | True for the simple code, false for the better one | Look at every block size |
| With very few buffers, twice as many beat a better order | False in 199 of 810 cases | True when $N>B$ and $2B\le1+b/a$ |
| If each buffer changes hands in time, no tile is late | The test does not see the queue at the port | One pass over all tiles decides it |
| Logging tiles in minus tiles out is enough | Nine pairs of rhythms agree in it | Log both numbers |
| Folding the address with XOR is a safe default | It stalls at strides next to 32 | The plain map with an odd stride |
| Our plans for shared ports were the best | 126 could be beaten, by up to 6 cycles | Taking turns, or a full search |
| The first image holds no code | It pairs five characters with five colours | A scheme for 35 bits |
| The title of the thirteenth image is reversed | The last character moves to the front | A rotation of three |
| The letters that cost least are also the best ones to guess | Cost says nothing about how likely they are | Rank guesses by probability |

The last row deserves an example. In the clock with letters of one year and three, the cheapest words are 早, then 早早. Prepare two guesses, and suppose 早 has chance 0.55 each time and 晚 0.45. The cheap pair adds 早早, which is right with chance $0.55^2=0.3025$, where 晚 is right with chance 0.45. So choosing by cost gives away 0.1475 of a letter.

The right rule works on the tree of guesses. Let $R_v$ be the chance that guess $v$ is reached and $F_v(j)$ the most letters that $j$ guesses from $v$ down can be expected to win. If each guess costs one unit, then

$$F_v(j)=R_v+\max_{\sum_uj_u=j-1}\ \sum_uF_u(j_u),\qquad F_u(0)=0.$$

If a set $S$ of guesses wins $\tau_x(S)$ letters and takes time $T_x(S)$ in situation $x$, which comes up with frequency $\pi_x$ whatever we choose, the best long-run rate is the $\lambda$ that solves $\sum_x\pi_x\max_S[\tau_x(S)-\lambda T_x(S)]=0$.

## What has been checked

[The study](https://github.com/Foundation-0/math0/tree/main/studies/eim1-pisano-clocks-and-waiting-duality) holds the proofs, the programs and the data for the first round of this work.

- [Written proofs](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/PROOFS.md) cover its general statements.

- Two Lean files hold [21 theorems about the pieces](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/PisanoClocksWaitingDuality.lean) and [18 about the links between them](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/Eim1DeepSynthesis.lean), with 5 helpers.

- A third Lean file holds [44 theorems on the spectrogram, golden wheel, induction horizon, quadratic unit rigidity, Galois discriminants, dual-cone $C_5$ chords and cube counts](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/Eim1BlitzTheorems.lean). Across all three files there are no gaps and no axioms beyond Lean's standard three.

- Two Python programs make [37 checks](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/verify_pisano_waiting.py) and [81 checks](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/verify_deep_interweaving.py) using only the Python standard library.

- A third program makes [9 exact algebraic, integral-homology, MacWilliams and 16-test matched-null checks](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/verify_eim1_continuum.py) using only the Python standard library.

We damaged the input of the first two programs in twelve ways, one at a time, and all twelve were rejected.

The period law is proved on paper for every $q$. Lean confirms it for $q\le40$, and the first program for $q\le60$ and for all 1,440 minutes of the day. The rule for a unique fastest rhythm is also proved on paper and checked by program. The picture, the dated posts and the tests against chance rest on the programs alone.

This post goes further than the study. Fifteen Lean theorems about blocks, trees of letters, batches and bursts are in the pull request linked above, which was still open when we wrote this. The other newer results are proved on paper and tested by a separate program in ten groups, which gives the same output on every run.

That program and its proofs are not published yet, and here we give reasons and not full proofs.

They include the returns of the longer clocks, names that survive, stories of who waited for whom, the price of a second message, the counts for *Singing Lear*, the smallest machine for a dial, and the daughter's memory.

The sections on the dial as a machine, shared ports, short summaries, the rest of the archive and the four further structures are newer still. The program that tests this site's figures works out what Figures 30 to 44 claim a second time, by other means. For instance it finds the least time of a copy by raising start times until no rule is broken.

It also repeats the 6,048 sorted programs, the 72 searches for the least number of buffers, the 542 late streams, the four pairs of thirteen, the 108 text dials, and all 32 spectrogram partials with their $935/906$ separation.

It checks the $\mathbb{Z}[\varphi]$ three-distance sum for $N = 3$ to 60, the 16-symbol Walsh-Hadamard horizon cliff at lag 21, and the dual-cone $C_5$ chord partition with the degree-48 Galois split.

Other numbers rest on programs that are not published: the counts of pages and stored strokes, the 87 machines settled by search alone, the pooled buffers, the 22 entries of the repeating plan, the 2,144 cases of twin strides, the random rings, the five tests against chance, the sub-pixel spectrogram and radial dot fits, and the 200-trial ablation on the daughter's trained matrices.

The timing model and the chip measurements answer separate questions. The 4,490 and 4,506 cycle counts are the recorded copy times. The stall envelope explains when the model changes their ordering. The calculated wire and bus multipliers need the switching and traffic assumptions stated with them.

A smaller program recomputes 21 facts from the archive. These are its checks, under the names it prints.

| Check | What it confirms |
|---|---|
| `vow.word_count_77` | The vow has 77 words, eleven lines of seven |
| `vow.primary_IDOOURSLEAR` | The repaired lines spell IDOOURSLEAR |
| `vow.error_positions_are_base7_plus_1` | The wrong places, less one, are the base-7 digits of "YOURS." |
| `vow.comment_24424675367_equals_positions` | The number 24424675367 is the list of wrong places |
| `vow.comment_in_capture` | That number is in the report's copy of the vow |
| `vow.detect_112_of_784` | 112 of 784 further misreadings are noticed |
| `vow.eleven_lines_is_minimal` | Ten lines are too few for six characters |
| `clock.55us` | How finely 24 one-year letters fix the time of day |
| `clock.pisano_16_144` | The periods for sixteenths and for ten-minute marks both come to 24 |
| `clock.return_grid_gcd` | The rule for which times come home at each age |
| `dye.word_length_parity_1011100` | The line about winter wool gives 1011100 |
| `fifo.R_B_table` | The price of a burst for each limit $B$ |
| `waves.gini_witness_41_25` | The mix of loads with ratio 41/25 |
| `dials.fastest_count_formula_n_le_12` | The number of fastest rhythms, for up to 12 transfers |
| `dials.census_159_b2_b4` | The 159 rhythms by number of beats |
| `lear.parity_rank_37_dim_27` | The cube has 37 independent checks and 27 free places |
| `rings.pair_partition` | $136=45+7+26+58$ |
| `daughter.theme_tables_sum` | The theme tables add up to 1,689 and $2^{20}$ |
| `daughter.theme_total_variation` | The two theme lists differ by 0.1415 |
| `darwin.diagonals` | Both diagonals of Darwin's square |
| `darwin.announced_copy_differs_in_one_char` | The announcement differs from the square in one character |

We recomputed the daughter's figures from the public weights. The weights are not in the study, so its programs do not check them. The table of her five readers, the split of her lists, the share she copies and the picture of her gates were worked out twice, by two programs written separately, on the same ten poems. Other poems would give somewhat different numbers.

The archive is a published selection, so what is missing from it proves nothing. The dating of the picture trusts the poem's own rule for placing dots. The proofs have not been refereed by a person.

## Open questions

Three questions from the first version of this post now have answers. Which fractions come home when letters last $1,2,\dots,k$ years is settled in [the test for every length of letter](#a-test-for-every-length-of-letter).

How many stories fit the finishing times of a network is a determinant, in [who waited for whom](#who-waited-for-whom). And the exchange between a second message and the misreadings noticed has a formula for [codes that are not perfect](#codes-that-are-not-perfect).

These are still open.

1. Can the period law be proved in Lean for every $q$? The paper proof is short, but it needs the conjugate and a finite permutation.

2. Could the unpublished posts supply enough matches to make the bound $n\le s\cdot2^b$ say something about this group?

3. The curve that ties the skew of the load to the cost of a barrier has a closed form when columns may be as tall as they like. What is it when they may not?

4. Is there a formula for the best time with shared ports when there are fewer than $B^*$ buffers? We settle small cases by search, and some rest on that alone.

5. The full grid of *Singing Lear*, the menus of the rhythm game, the way the voices of the choir were paired and the daughter's conversations word by word are not in the archive. Each would settle something that is only an assumption here.
