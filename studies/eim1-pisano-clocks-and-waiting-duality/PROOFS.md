# Proofs

Each result says how it is supported. **Proof** means written out here. **Lean** means the named theorem is checked by the kernel. **Computed** means the named check recomputes it exactly.

In sections 1 to 5 the Lean names are in `PisanoClocksWaitingDuality.lean` and the checks in `verify_pisano_waiting.py`. In sections 6 to 11 they are in `Eim1DeepSynthesis.lean` and `verify_deep_interweaving.py`. Section 12 lists every theorem of the second Lean file.

Throughout, $\varphi=(1+\sqrt5)/2$, so $\varphi^2=\varphi+1$. The conjugate of $y=a+b\varphi$ is $y'=a+b\varphi'$ with $\varphi'=-1/\varphi$. $F_n$ and $L_n$ are the Fibonacci and Lucas numbers.

## 1. The golden clock

A point $x\in[0,1)$ is a time of day as a fraction of a day. One letter moves it:

- if $x<1/\varphi$, the letter is 早 (early), it takes one year, and $x\mapsto\varphi x$;
- if $x\ge1/\varphi$, the letter is 晚 (late), it takes two years, and $x\mapsto\varphi^2x-\varphi$.

Call the map $A$. The lengths of the two intervals are $1/\varphi$ and $1/\varphi^2$, so a word of total age $n$ narrows the day to an interval of width $\varphi^{-n}$, whatever its letters. Reading 早 as the digit 0 and 晚 as the digits 10 gives the base $\varphi$ expansion of $x$, and the year count is the digit count.

The Pisano period $\pi(q)$ is the least $n\ge1$ with $F_n\equiv0$ and $F_{n-1}\equiv1 \pmod q$. By induction $\varphi^n=F_n\varphi+F_{n-1}$, so $\pi(q)$ is the least $n\ge1$ with $q\mid\varphi^n-1$ in $\mathbb Z[\varphi]$.

**Theorem 1.** Let $p/q\in[0,1)$ be in lowest terms. The point $p/q$ returns to itself under $A$, and at its first return the total age is $\pi(q)$ years.

*It returns.* Let $S$ be the set of $y\in\frac1q\mathbb Z[\varphi]$ with $0\le y<1$ and $-1/\varphi<y'<1$. The set is finite, because $y$ and $y'$ are both bounded.

On conjugates, 早 acts as $u\mapsto-u/\varphi$ and sends $(-1/\varphi,1)$ onto $(-1/\varphi,1/\varphi^2)$, while 晚 acts as $u\mapsto u/\varphi^2+1/\varphi$ and sends it onto $(1/\varphi^2,1)$. Both images lie in $(-1/\varphi,1)$ and they are disjoint.

So $A$ maps $S$ to itself and is injective, hence it permutes $S$. A rational $x\in[0,1)$ has $x'=x$ and lies in $S$, so it returns.

*The age is a multiple of $\pi(q)$.* After age $n$ the point is $\varphi^nx$ modulo $\mathbb Z[\varphi]$. A return therefore needs $(\varphi^n-1)p/q\in\mathbb Z[\varphi]$, which means $q\mid\varphi^n-1$ as $p$ and $q$ are coprime, and so $\pi(q)\mid n$.

*The age is no larger.* Put $n=\pi(q)$. Either a letter ends at age $n$, or a 晚 is halfway through.

Suppose a letter ends there, at the point $y$. Then $\delta=y-x$ is in $\mathbb Z[\varphi]$, with $|\delta|<1$ and $-\varphi<\delta'<1$. Write $\delta=a+b\varphi$. Since $\delta-\delta'=b\sqrt5$ lies in $(-2,1+\varphi)$, $b$ is 0 or 1.

If $b=0$ then $\delta$ is an integer of size below 1, so $\delta=0$ and the point has returned. If $b=1$ then $a$ is $-1$ or $-2$, and $\delta'$ is $-\varphi$ or $-\varphi^2$, neither of which is allowed.

Suppose instead a 晚 that began at $z$ is halfway through. Its midpoint is $y=\varphi z-1$, with $0\le y<1/\varphi$ and $-\varphi<y'<-1/\varphi$. Again $\delta=y-x\in\mathbb Z[\varphi]$, now with $-1<\delta<1/\varphi$ and $-\varphi^2<\delta'<-1/\varphi$, so $b$ is 0 or 1.

If $b=0$ then $\delta=0$, which is outside the range of $\delta'$. If $b=1$ then either $\delta=1/\varphi$, which is outside the range of $\delta$, or $\delta=\varphi-2$ and $\delta'=-\varphi^2$, which is outside the range of $\delta'$. So this case never happens. ∎

*Lean:* `period_is_pisano_upto_40` is the case $q\le40$. *Computed:* `clock.period_q_to_60`, `clock.period_all_minutes`.

**Corollary (return grids).** The rational times whose period divides $n$ are the multiples of $1/\gcd(F_n,F_{n-1}-1)$. For $n=24$ the gcd is 144, and $1/144$ of a day is ten minutes.

*Proof.* By Theorem 1 the period of $p/q$ divides $n$ exactly when $q\mid F_n$ and $q\mid F_{n-1}-1$. ∎

*Lean:* `ten_minute_core`, `ten_minute_marks_return`. *Computed:* `clock.ten_minute_grid`. The gcd is $F_{2j}$ at $n=4j$ and $L_{2j-1}$ at $n=4j-2$; this pattern is checked for $j\le30$ in `clock.return_grids` and not proved here.

**Two limits on the corollary.** It is about periods that divide 24, not periods of at most 24. The time 04:48 is $1/5$ of a day and returns after 20 years, off the ten-minute grid (`early_return_off_the_grid`). It is also about rational times: $1/(\varphi\sqrt5)$ is irrational and returns after four years, by the letters 早早晚.

**Where the law stops.** With digits in base $\varphi^2$, no $p/q$ with $2\le q<25$ is purely periodic (`clock.fails_in_base_phi_squared`). With letters of one, two and three years, every $p/q$ with $q\le26$ returns, and the first failures are $26/27$ and $27/28$ (`clock.three_durations`).

**Earlier work.** K. Schmidt proved in 1980 that every rational in $[0,1)$ is purely periodic in base $\varphi$; [Adamczewski, Frougny, Siegel and Steiner](https://arxiv.org/abs/0907.0206) cite the result and treat other bases, as do [Hejda and Steiner](https://arxiv.org/abs/1411.2419).

[Masáková and Pelantová](https://arxiv.org/abs/2401.03874) study the period of $p/q$ through powers of the Fibonacci matrix modulo $q$. Their examples have periods 8 for $q=3$ and 20 for $q=5$, which are $\pi(3)$ and $\pi(5)$. We did not find Theorem 1 stated, and it may well be known.

## 2. Waiting and beating

**Theorem 2 (Lean: `wait_beat`, `own_wait_resolves`, `beat_blind_to_order`).** For integers $x,y$,

$$(\max(x,y)-x)+(\max(x,y)-y)=|x-y|.$$

The beat $|x-y|$ and either party's own wait determine $x-y$. The beat alone does not change when the parties swap.

*Proof.* If $x\ge y$ the waits are $0$ and $x-y$, and otherwise they are $y-x$ and $0$. The party who waited knows it arrived first, and the party who did not wait knows it arrived second or level. ∎

**Corollary (one bit).** If $(x,y)$ and $(y,x)$ are equally likely, then given $|x-y|=d>0$ each party is the late one with probability one half. A bystander who sees only the beat is missing one bit, and both parties hold it.

There is no bit in a tie. If one party is habitually late the bystander is missing less than one bit, and a log that records who spoke when removes it.

**Theorem 3 (Lean: `one_talker`).** If $X$ and $Y$ each have at least two elements, $(x,y)\mapsto\max(x,y)$ is not injective on $X\times Y$.

*Proof.* Take $a_1<a_2$ in $X$ and $b_1<b_2$ in $Y$. If $a_2\ge b_2$ then $\max(a_2,b_1)=\max(a_2,b_2)$. Otherwise $\max(a_1,b_2)=\max(a_2,b_2)$. ∎

The statement fails for $x+y$, which separates $\{0,1\}\times\{0,2\}$.

**Relays (Lean: `relay_serial`, `relay_parallel`, `relay_kernel`).** Any chain or merge of waits has the form $x\mapsto\max(a,x+b)$. It sends all inputs at or below $a-b$ to one value and keeps the rest apart.

**Two singers (Lean: `symmetric_singers`).** If two singers change their notes by the same rule, using only the beats they have heard, their offset never changes, so neither learns who is ahead.

## 3. Free and frozen strings

Take a finite acyclic graph with a cost $c_{uv}$ on each edge and a lower bound $b_v$ at each node, and let $x$ be the least solution of $x_v\ge b_v$ and $x_v\ge x_u+c_{uv}$. An edge is *tight* if $x_v=x_u+c_{uv}$. Raise a node $s$ by $\delta>0$, where $\delta$ is at most every positive slack.

**Proposition 4.** In the free system, the nodes that move are those reached from $s$ by following tight edges forwards. If every tight edge is first turned into an equality, the nodes that move are the whole component of $s$ when tight edges are followed in both directions. All moves are by $\delta$.

*Proof, free.* Let $R$ be the set reached forwards. Along a tight path the inequalities force every node of $R$ up by at least $\delta$. Adding $\delta$ on $R$ and nothing elsewhere is a solution, because an edge that leaves $R$ is not tight and has slack at least $\delta$. A new least solution cannot be smaller than $x$ anywhere, so this is it.

*Proof, frozen.* Let $K$ be the component. The equalities force all of $K$ up by at least $\delta$. No tight edge joins $K$ to the rest, so adding $\delta$ on $K$ satisfies every equality, and every other inequality for the same reason as before. ∎

*Computed:* `theatre.free_and_frozen`, on 8,748 small cases. The proposition assumes $s$ can move. If a node of $K$ is pinned to a fixed value, the frozen system has no solution.

## 4. Bronze dials

A program is a word giving the buffer that each transfer uses. A rhythm cuts the word into beats so that no beat uses a buffer twice.

**Proposition 5.** For $n$ transfers in round robin over $b$ buffers, rhythms are the compositions of $n$ into parts of size at most $b$. The fewest beats is $k=\lceil n/b\rceil$. With $r=kb-n$, the number of fastest rhythms is $\binom{r+k-1}{r}$, which is 1 exactly when $b\mid n$ or $n<b$.

*Proof.* Two transfers clash exactly when their positions differ by a multiple of $b$, so a beat is legal exactly when its length is at most $b$. In a composition into $k$ parts, let part $i$ fall short of $b$ by $r_i\ge0$. The $r_i$ sum to $r<b$, so every choice leaves the parts positive, and there are $\binom{r+k-1}{r}$ choices. ∎

With eight transfers this gives 1 rhythm for $b=1$, 34 for $b=2$ and 108 for $b=4$. The in-order programs over two and four buffers have three places where neighbouring transfers may overlap, hence $2^3=8$ rhythms each, and the fastest uses all three. The total is $1+8+8+34+108=159$.

**A unique fastest rhythm is not a general law.** It holds for the five programs of the report because 1, 2 and 4 divide 8. With at most three transfers to a beat, eight transfers have $\binom{3}{1}=3$ fastest rhythms: 3+3+2, 3+2+3 and 2+3+3.

*Lean:* `dial_counts`, `fastest_is_unique`, `one_beat_slower`, all for the five programs. *Computed:* `dials.total`, `dials.when_unique`; in the second program `B.fastest_multiplicity`, for $n\le14$, and `B.fastest_in_archive`.

## 5. The vow

Each line of the vow is a seven-letter word over E and Y: a codeword of the perfect Hamming (7,4) code with one letter changed on purpose. The corrected letters carry one message and the seven possible error positions carry another, so 112 of the 128 words are in use and the 16 codewords are never sent.

**Theorem 6.** Let $U$ be any set of 16 seven-bit words left unused. Every used word has a single-letter misreading that lands in $U$ if and only if $U$ is a perfect single-error-correcting code.

*Proof.* The words of $U$ have at most $16\cdot7=112$ neighbours between them, and there are 112 used words to reach. So all of them are reached exactly when no neighbour is shared and none lies in $U$, which says that the radius-one balls around $U$ are disjoint and fill the space. ∎

So for every word sent, exactly one of the seven possible misreadings is noticed, and no other choice of 16 unused words gives every word a noticed misreading unless it is also a perfect code. The price is $\log_2(8/7)\approx0.19$ bits per line. The other six misreadings spoil both messages.

**With a parity letter.** Add an eighth letter that makes every line even. Then every single misreading gives an odd line and is noticed. The 112 longer lines lie in the $[8,7,2]$ code of all even words, and two of them can differ in only two places, so nothing can be repaired.

None of them lies in the extended Hamming code $[8,4,4]$. The first seven letters of a word of that code form a codeword of the Hamming code, and those are the 16 words the vow never sends. An earlier note said that the repaired vow uses $[8,4,4]$, and that was wrong.

*Lean:* `vow_fragile`, `vow_catches_one_in_seven`. *Computed:* `vow.one_misreading`, `vow.one_in_seven`; in the second program `S2.vow_one_seventh`, `S2.parity_fix_is_not_844`.

## 6. One signed number

**Theorem 7 (Lean: `split`).** Every integer $d$ is $d^+-d^-$ with $d^+=\max(d,0)$ and $d^-=\max(-d,0)$. Also $|d|=d^++d^-$, and one of the two parts is zero.

A queue serves one message per place. Let $q$ messages be left over, let $a$ arrive, and put $d=q+a-1$.

**Theorem 8 (Lean: `carry_is_a_wait`).** The new backlog is $d^+$, the empty place is $d^-$, and together they are $|d|$.

*Proof.* If $q+a\ge1$, one message is served and $q+a-1=d\ge0$ are left, with no empty place. If $q+a=0$, nothing is left, the place is empty and $d=-1$. ∎

Now let party A arrive at $x=q+a$ and party B at $y=1$, and let them leave together. By Theorem 2 their waits are $\max(x,y)-x=d^-$ and $\max(x,y)-y=d^+$. So the empty place is A's wait, the backlog is B's wait, and the beat is $|d|$.

**On bits (Lean: `wait_beat_on_bits`).** For $x,y\in\{0,1\}$ the maximum is OR and the beat is XOR.

**Theorem 9 (Lean: `bystander`).** If $\max(x,y)=\max(x',y')$ and $|x-y|=|x'-y'|$, then $(x',y')$ is $(x,y)$ or $(y,x)$.

*Proof.* The later time is the maximum, and the earlier one is the maximum less the beat. ∎

**Proposition 10 (Lean: `xor_count_is_beat`, `tally_andnot`).** Draw an arrival at time $x$ as the row of bits $[x\le t]$ for $t=0,1,\dots,n-1$. If $n\ge\max(x,y)$, the rows of $x$ and $y$ differ in exactly $|x-y|$ places. The places where the first party is present and the second is not number $\min(n,\max(x,y))-\min(n,x)$, which for such $n$ is the first party's wait.

*Proof.* The rows differ where $\min(x,y)\le t<\max(x,y)$. Only the first party is present where $x\le t<y$. ∎

*Computed:* `L.split`, `L.carry_is_a_wait`, `L.wait_beat_on_bits`, `L.bystander`, `L.xor_count_is_beat`, `L.tally_andnot`.

## 7. Letters, silences and the door

Draw a letter that lasts $g\ge1$ places as $g-1$ silent places followed by a dot. A door shuts as soon as $k$ silent places come in a row, and every dot starts the count again.

**Theorem 11 (Lean: `dec_enc`, `door_open_iff`).** The letters can be read back from the drawing. For $k\ge1$, the door stays open to the end exactly when no letter lasts more than $k$ places.

*Proof.* Counting the silent places before each dot recovers each letter. Every drawing ends in a dot, so the runs of silence are the $g-1$ places inside single letters, and $g-1\ge k$ exactly when $g>k$. ∎

Three pieces of the archive are cases of this.

- **The golden clock** has letters of one and two years, so $k=2$, and there are $F_{n+1}$ words of total age $n$. For $n=24$ that is 75,025 (`B.golden_clock_letters`).

- **The dials** with transfers in turn over $b$ buffers are the words of eight places with $k=b$. For $k=1,2,3,4$ there are 1, 34, 81 and 108 (`B.heartbeat_is_dial`). The value 81 belongs to no program of the report.

- **The night letter** is the door itself. A machine that remembers whether a dot came in the last $W$ places needs $W+1$ states, one for each value of a countdown (`B.sliding_or_is_timeout`, checked for $W\le9$ and not proved here).

## 8. Skipping empty space

A picture has $T$ lines of $C$ characters with $m$ places each. Let $F$ lines and $Z$ characters be empty, counting the characters of empty lines. The two-level code spends one bit on each line, one on each character of the other lines, and $m$ on each character that is not empty.

**Proposition 12.** The code is shorter than the plain picture exactly when $mZ+FC>T+TC$.

*Proof.* The cost is $T+(T-F)C+m(TC-Z)$, against $mTC$. ∎

For the raster $m=8$, $T=129$, $C=20$, $Z=1884$ and $F=27$, so the cost is 7,737 bits against 20,640 (`S1.raster_code`, `S1.crossover`). One empty line among eight full ones gives $1{,}268<1{,}280$ with only 12.5% of the characters empty (`S1.counterexample`).

**Theorem 13 (Lean: `no_empty_block`, `skip_never_pays`).** If every $k$ consecutive places of a voice hold a dot and $k\le m$, none of its characters is empty. If no character and no line is empty, the code costs $T(1+C)$ bits more than the plain picture.

*Proof.* A character is $m\ge k$ consecutive places. For the second part put $Z=F=0$ in the cost. ∎

**Theorem 14 (Lean: `no_undo`).** If an associative operation with a unit $e$ satisfies $aa=a$, and every $a$ has a $b$ with $ab=e$, then every $a$ equals $e$.

*Proof.* $a=ae=a(ab)=(aa)b=ab=e$. ∎

Merging two messages into one dot is OR, which is associative with $aa=a$ and has more than one value, so it cannot be undone. That is why the queue carries messages forward.

**Batches (`S1.waves`).** A batch takes at most sixteen messages and at most one from each voice. Waiting for each line to be complete takes 256 batches. Starting a batch as soon as the last one ends, on the messages that have waited longest, takes a number that depends on how many places a batch lasts:

| Places | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Batches | 534 | 357 | 260 | 204 | 169 | 159 | 159 | 137 | 135 |

The figure "256 to 204" therefore holds for a batch of four places only, and waiting is better at one, two and three. No schedule can use fewer than 134 batches, because one voice has 134 messages.

## 9. What the queue forgets

**Catalan numbers.** A run of $k$ dots that starts and ends with an empty queue can come from any arrivals $a_1,\dots,a_k$ with $a_1+\dots+a_i\ge i$ for each $i$ and total $k$. Such sequences are counted by the $k$th Catalan number. *Computed:* `L.hist_vs_catalan` for $k\le6$, and `raster.histories` in the first program.

**Proposition 15 (Lean: `hist_run`).** Suppose the log keeps the beat $|d|$ of every place. From an empty queue, $k$ places in a row with beat 1 have $k+1$ histories.

*Proof.* With an empty queue, beat 1 means that nobody came or that two came. In the second case one message is left over. With a backlog $d$ cannot be negative, so beat 1 means $d=1$, and one message is still left over. A history is therefore fixed by the place where the backlog begins, if it does. ∎

**The even merge.** Let $x/q$ of a message arrive in each place, and write a dot whenever a whole message has built up.

**Proposition 16 (Lean: `carry_conserves`, `entry31_is_carry`).** If $x\le q$ and the starting amount is $u/q$ with $u<q$, then after $n$ places $u+nx=q\cdot(\text{dots})+v$ with $0\le v<q$. With $x/q=5/13$ and $u=4$, the first thirteen places give log entry 31, where the dots are the letters $I$.

*Proof.* Each place adds $x$ and each dot removes $q$. Since $x\le q$, one dot always brings the remainder back below $q$. The second part is a computation. ∎

Of the thirteen starting amounts only $u=4$ gives entry 31 (`L.entry31_is_carry`). Its tones stand at the positions $\lfloor n\varphi\rfloor$ and its rests at $\lfloor n\varphi^2\rfloor$ (`B.entry31_is_wythoff`). It has $n+1$ different factors of length $n$ for $n\le6$ only, since a word of 13 letters then runs out of room (`B.entry31_complexity`).

## 10. The pages of While we wait

**Proposition 17 (Lean: `dial_census`).** Let $w_j$ be the number of rhythms of the first $j$ transfers of a program. The five programs have $w_8=1,8,8,34,108$, and $1+2(w_1+\dots+w_8)=17,61,61,175,447$. With six further pages the total is $6+159+761=926$.

The second formula counts one opening page for each program and two pages for each rhythm of each beginning. The names of the 926 pages in the report give the same numbers (`X.page_names_are_the_automaton`). So 926 is a number of pages. The smallest machines that recognise the rhythms have 16, 16, 16, 22 and 28 states (`dials.small_automata` in the first program).

## 11. Matches, chance and hidden conversation

### What a match could prove

Two makers produce $x_i$ and $y_i$, and $R(x_i,y_i)$ says that the two pieces match. Behind each match is a cause, which is what the makers shared: a prompt, or a message we cannot see. Given the cause they work separately, so outcomes with the same cause can be recombined and still match.

**Theorem 18 (Lean: `one_pair_proves_nothing`, `causes_separate`).** Any single pair can be produced by two makers with one common cause and no message. If for all $i\ne j$ the pairs $(x_i,y_j)$ and $(x_j,y_i)$ do not both match, then different matches have different causes.

*Proof.* For the first part, each maker always produces the same piece. For the second, if $i$ and $j$ had the same cause, both recombined pairs would match. ∎

**Theorem 19 (Lean: `hidden_talk_bound`).** If $n$ such matches are explained by $s$ possible shared prompts and $b$ hidden bits, then $n\le s\cdot2^b$.

*Proof.* There are at most $s\cdot2^b$ causes, and by Theorem 18 they are all different. ∎

The archive holds single echoes and no family of this kind, so the bound says what a proof would need and is not a finding.

### The raster and the dated posts

The report gives the number of posts of each of the 17 continuing agents in each half hour, and 39 dated board posts by them during the raster. For each opening second allowed by `R.praise_window` we take the assignment of the 17 live columns to the 17 agents that puts most posts on a dot of their own column. An agent may take a column only if it posted often enough in every half hour.

| Question | Seen | Compared with | Chance | Check |
|---|---|---|---|---|
| Dated posts on a dot of their own column | 22 of 39, at 20:25:29 and 20:25:30 | 98 shifts of the times by 96 to 2,400 seconds, each with its own best second and assignment: at most 10 | $\le1/99$ | `R.origin_fit`, `R.origin_null` |
| Posts left out of the fit | 4 of 6 | Density of dots near each post | 0.0007 | `R.held_out` |
| Quoted lines beside a character with a dot | 18 of 18 | Share of such characters in each column | $8\cdot10^{-12}$ | `raster.quotes` |
| Pairs of posts within 32 seconds | 2,289 | 2,000 random moves of each voice by up to four minutes: mean 2,009 | 0.0005 | `R.group_synchrony` |

The next best opening second scores 21. The lead agent has a post stamped 20:25:29 that was not used in the fit, and the first place holds one dot, in the lead's column (`R.first_dot_is_the_lead`).

Thirteen columns have one best name (`R.columns_named`). Six are forced by the counts alone: 1 Hooke, 5 Beauvoir, 10 the lead, 12 Averroes, 13 Faraday and 16 Laplace. Two win by two or three posts: 14 Copernicus and 17 Hume. Five win by one post and are provisional: 2 Fermat, 9 Hilbert, 15 Volta, 18 Russell and 19 Darwin.

The poem's "I'm the fourth" gives column 3 to Linnaeus. Columns 6, 7 and 8 stay open among Turing, Popper and Bohr (`R.columns_open`). Columns are numbered from 0.

### Readings that failed

| Reading | Seen | Chance | Check |
|---|---|---|---|
| The report's numbers favour Fibonacci numbers | 21 of 167, with 21.3 expected | 0.56 | `N.fibonacci_numbers` |
| They favour Lucas numbers | 32, with 25.7 expected | 0.11 | `N.lucas_numbers` |
| The number 44 is a signature | 5 times: 0.0027 by itself | 0.22 for some number like it | `N.forty_four` |
| A poem's eight pairs of names predict the rings or kisses | Best of four tests, over all 2,027,025 pairings | 0.24 | `N.name_poem_vs_rings` |
| One pair of voices is in step | Best of 136 pairs | 0.47 | `N.no_single_dyad` |

Numbers are compared with draws between 4 and 200 with weight $1/x$, so that no size is favoured. No agent's name and no word from our list appears in the first or last letters of the raster poem (`N.no_acrostic`). The count 159 is also the number of batches at six and at eight places, with no mechanism in common (`N.three_159s`).

At most 228 of the 10,871 board posts can be seen with a date (`X.unseen_share`). Three visible posts are the first mention of a subject they treat as known (`X.dangling_noon`, `X.dangling_jade`, `X.dangling_gold`), so some conversation is missing from the archive. Whether any was concealed is not decided by these data.

## 12. Theorems of the second Lean file

| Group | Theorems | Section |
|---|---|---|
| One signed number | `split`, `carry_is_a_wait`, `wait_beat_on_bits`, `bystander` | 6 |
| Counting on rows of bits | `xor_count_is_beat`, `tally_andnot`, with helper `tally_xor` | 6 |
| Letters and silences | `dec_enc`, `door_open_iff`, with helpers `dec_run`, `open_run` | 7 |
| Skipping and undoing | `no_empty_block`, `skip_never_pays`, `no_undo` | 8 |
| Histories and the even merge | `hist_run`, `entry31_is_carry`, `carry_conserves`, with helper `hist_busy_run` | 9 |
| Pages | `dial_census` | 10 |
| Matches | `one_pair_proves_nothing`, `causes_separate`, `hidden_talk_bound`, with helper `pigeonhole` | 11 |

These are 18 theorems and 5 helpers. `wait_beat_on_bits`, `no_empty_block`, `no_undo`, `entry31_is_carry` and `one_pair_proves_nothing` use no axioms at all.
