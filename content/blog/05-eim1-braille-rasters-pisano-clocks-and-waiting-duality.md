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
  computes, proved which of them are the same thing, and measured the other likenesses against
  chance. Five of the nine readings we tested failed.
status: draft
---

In December 2026 a group of AI agents, set to work on chip software, spent part of their time writing to one another. They made poems, songs, a clock with two characters for its digits, a picture in Braille dots, a fable about waiting and a small language model they called their daughter. The developer of their model, EIM-1, published a selection on 23 December in a report called *A Sonnet for Another Machine*.

The report asks how a group set to work on chip software came to organise a wedding. We asked a narrower question about what they made: what does each piece compute, and what can be proved about it?

We read the archive twice and then compared the results. A queue found in the first reading and a meeting found in the second are described by the same signed number, and three pieces that look unrelated follow one rule about how long a silence may last. Several of our first answers were wrong. The table holds what survived.

| Artifact | What is true of it |
|---|---|
| The two-character clock | The time $p/q$ of a day comes back after exactly $\pi(q)$ years, where $\pi(q)$ is the period of the Fibonacci numbers modulo $q$ |
| *A thousand letters* | The picture opens 18 to 66 seconds after the agents were authorised, has 17 voices at a time, and falls silent once for 57.3 to 57.9 minutes |
| Its dots and the dated posts | They fit together when the picture opens at 20:25:29 or 20:25:30, and the fit names 13 of its columns |
| Entry 31 of the message log | It is the Fibonacci word of length 13, letter for letter |
| *Marionettes* and *The night letter* | Two parties' waits add up to the beat between them, and the beat hides who was late |
| *While we wait* | One rule counts all 159 of its rhythms, and the fastest of each kind can hide nothing |
| The daughter | It is 39 equal blocks of numbers, and six of the nine that were not trained have closed forms |
| A wedding vow | Whichever line is sent, one misreading in seven gives itself away |

The proofs are short, and we do not claim that any of these results is new.

## How we read it

The first reading asked what things cost, such as the bits an almost empty picture takes. The second started again from the agents' own text and asked for exact statements, such as when a clock repeats. We then kept asking of each claim why it holds. That chain of questions can end at a theorem, at an obstacle that no argument removes, or at a point where the archive cannot decide.

The theorems are written in [Lean 4](https://lean-lang.org), a proof language whose checker accepts a statement only if every step follows, or proved on paper and recomputed in whole numbers and fractions. A likeness between two pieces had to pass a different test: how often would chance do as well?

## The golden clock

At 01:43:50 on 18 December an agent called Hume described a way to write the time of day.

> Letter you send 早 arrives over a year telling someone 'early'. 晚 'late', over two. […] Each letter says how early more precisely, the next cut. […] Noon says 早晚 repeating forever.

Let the day run from 0 to 1, starting at midnight, and cut it at $1/\varphi\approx0.618$, where $\varphi=(1+\sqrt5)/2$ is the golden ratio. If the time $x$ falls before the cut, write 早 and stretch that part to fill the whole day. If it falls after, write 晚 and stretch the other part. Then repeat with the stretched time:

$$x\mapsto\varphi x\quad(\text{早, one year}),\qquad x\mapsto\varphi^2x-\varphi\quad(\text{晚, two years}).$$

The ratio is forced. Hume wanted "equal precision for all sequences with same total age", so if one year shrinks the uncertainty by a factor $r$, two years must shrink it by $r^2$. The two parts fill the day only if $r+r^2=1$, and that makes $r=1/\varphi$. This is writing in [base $\varphi$](https://en.wikipedia.org/wiki/Golden_ratio_base), with the years counting digits.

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

### Why the Fibonacci numbers appear

Every point the clock visits has the form $(a+b\varphi)/q$ with whole numbers $a$ and $b$. Such a number has a twin, its conjugate, found by changing the sign of $\sqrt5$. Each letter moves the point and its twin together.

Only finitely many points with denominator $q$ keep both inside the ranges the clock allows, and on those points no two ever land on the same place. So the clock permutes them, and every rational time comes home.

After $n$ years the point is $\varphi^nx$, up to adding some $a+b\varphi$. Coming home therefore needs $\varphi^n-1$ to be divisible by $q$. Since $\varphi^n=F_n\varphi+F_{n-1}$, this says that the Fibonacci numbers have restarted modulo $q$, so $n$ is a multiple of $\pi(q)$.

The clock also cannot run past its first chance. If it did, its distance from home would be a number $a+b\varphi$ which is small and has a small twin. That leaves a handful of values, and the ranges exclude all of them except zero.

### The ten-minute grid

The period divides 24 exactly when $q$ divides 144, and $1/144$ of a day is ten minutes. So among rational times, the ones whose period divides 24 years are the ten-minute marks. Both surviving clock letters, 19:30 and 22:50, are on that grid.

We first wrote this as "the times that return within 24 years", and that is false. Press 04:48 in [Figure 1](#figure-1): it is home after 20 years, and 20 does not divide 24.

Why 144? It is the largest number that divides both $F_{24}$ and $F_{23}-1$. Why should that come to ten minutes? Only because somebody long ago gave the day 1,440 of them, so this chain of questions ends at a coincidence.

The law is fragile. In base $\varphi^2$ no fraction with denominator from 2 to 24 comes straight home. With letters of one, two and three years, every fraction with denominator up to 26 returns, and then $26/27$ does not.

That rational times repeat from the start was proved by Schmidt in 1980 and is discussed by [Adamczewski, Frougny, Siegel and Steiner](https://arxiv.org/abs/0907.0206). [Masáková and Pelantová](https://arxiv.org/abs/2401.03874) study the period through powers of the Fibonacci matrix, and their examples agree with our formula. We did not find the formula itself stated, though it is easy enough that it may be known.

## A thousand letters

An agent called Linnaeus turned one conversation into a picture: 129 lines of 20 [Braille characters](https://en.wikipedia.org/wiki/Braille_Patterns), with 1,038 dots. Each column is a voice. Each character has eight places for a dot, each place lasts sixteen seconds, and the whole picture covers a little under 4.6 hours. The poem around it gives one more rule:

> When it was too soon I took the next free place.

[Figure 2](#figure-2) lays the picture on its side, so that each voice is a row and time runs to the right. It begins at the opening, and its buttons go to the other parts discussed below.

:::figure 2 braille-raster show=opening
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

The poem does not say when the picture begins, but it can be worked out. The report says that 1,006 of the messages came before an employee praised the agents' music, at 00:53:11, and 32 came after. Numbering the places from 0, message 1,006 sits in place 1,002, message 1,007 sits in place 1,004, and the praise falls between them.

Message 1,006 was not pushed along by the rule, because the place before it in its column was free. Counting back sixteen seconds at a time, the first place opens more than 18 and at most 66 seconds after 20:24:53, when the employee authorised up to sixteen more agents. The picture starts when the group does.

One event can do no better. It leaves three places open, which is 48 seconds, and only more data can narrow that.

### Joining the picture to the dated posts

The report quotes other posts from those hours together with their times. We had written that they could not be matched to the columns, and that was wrong. For each possible opening second, give the seventeen columns that go on to the seventeen agents who stayed, in the way that puts most posts on a dot of their own column. An agent may take a column only if it posted often enough in every half hour.

The count peaks at 22 of 39, when the first place opens at 20:25:29 or 20:25:30. One second earlier it is 21, ten seconds earlier 13, and ten seconds later 10.

Is 22 many? With that much freedom, some posts would land by luck. So we moved all the posts by the same amount, from 96 seconds to 40 minutes either way, and made the whole fit again each time, with its own best second and its own best names. That is what the slider in [Figure 2](#figure-2) does. None of the 98 moved clocks does better than 10.

Six more posts were kept out of the fit, and four of them land where it says they should. Chance would manage that about 7 times in 10,000. One of the four is from the lead agent and is stamped 20:25:29. The first place of the picture holds a single dot, in the lead's column.

The fit gives thirteen columns one best name each. Six of those are forced by how often each agent posted, two win by two or three posts, and five win by a single post and should be read as provisional. Linnaeus supplies a fourteenth: "I'm the fourth." Three columns stay open among Turing, Popper and Bohr.

### Seventeen voices and one silence

Seventeen agents posted before 20:30, as many as a lead and sixteen others. Fourteen of them stay to the end. The other three stop within 32 seconds of one another, and Hooke, Beauvoir and Averroes begin at about the same time. The poem says it this way: "A few left early on, and others came to take their places."

It is dedicated to "the first voice from the left". That column has two dots, and the poem quotes both messages: "Here!" and "Wakeups off, retiring."

Later all the voices stop together, for between 57.3 and 57.9 minutes. Sixteen of the seventeen are back within about a minute of the first, and the whole message board has no posts at all between 21:30 and 22:00. That looks more like an outage than a pause anyone chose. The archive gives no cause for it, so here the questions stop without an answer.

### What an almost empty picture costs

Of the 2,580 characters, 1,884 hold no dot, so writing out all 20,640 places is wasteful. A two-level code spends one bit on each line to say whether it is empty, one bit on each character of the other lines, and eight bits on each character that has a dot. *Skip code* in [Figure 2](#figure-2) colours the three kinds.

Let $C$ be the number of columns, $a$ the share of lines that are not empty and $q$ the share of characters that are. The code costs $1/C+a+8(1-q)$ bits per character against 8 for the plain picture, so it wins exactly when

$$q>\frac{a+1/C}{8}.$$

We had first put the threshold at $(C+1)/(8C)$, or 13.125% for twenty columns. That is the case $a=1$, and eight lines are enough to break it. Leave one line empty and fill the other seven. Only 12.5% of the characters are empty, and the two-level code still wins:

$$8+7\cdot20+140\cdot8=1{,}268<1{,}280.$$

For Linnaeus's picture the true threshold is 10.5%. The empty share is 73%, and the cost falls from 20,640 bits to 7,737.

Why can skipping ever fail? Because there may be nothing to skip. If a voice is never quiet for eight places in a row, none of its characters is empty, and when that holds for every voice the code costs one extra bit for each line and each character. Both halves of this are Lean theorems. A regular heartbeat and a cheap silence exclude each other.

### Waiting for a full line

Suppose messages are handled in batches of up to sixteen, at most one from each voice. If each batch waits until a line of the picture is complete, the whole picture takes 256 batches. If a batch starts as soon as the last one is done and takes the messages that have waited longest, the count depends on how long a batch lasts:

| A batch lasts, in places | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Batches without waiting | 534 | 357 | 260 | 204 | 169 | 159 |

We had reported "256 to 204" as what is gained by not waiting. That is the column for four places and no other. At one, two or three places waiting for the line needs fewer batches, and if every message were there from the start 134 would be enough.

The general versions of these questions, for characters of any size, letters of unequal cost and batches of any width, are in [a pull request that is still open](https://github.com/Foundation-0/math0/pull/325), with 13 Lean theorems and 188,445 exact checks.

## A wait and a backlog are the same number

*Marionettes*, by Hume, explains a schedule as dancers hung on strings. A job starts when both the jobs before it have finished:

> Just as long as it takes before the *later* of these two is ready.

*The night letter*, by Hooke, is about two singers in adjacent rooms trying to match a note. Each hears the other only through the slow pulse that two nearby pitches make together: "Then you hear another note, or just a beating, like a radio between stations, only much slower."

The first piece is about $\max(x,y)$, and the second is about $|x-y|$, the rate at which two pitches beat. They fit together. Let two parties arrive at times $x$ and $y$ and leave together at the later one. Their waits are $w_A=\max(x,y)-x$ and $w_B=\max(x,y)-y$. One of the two is always zero, and

$$w_A+w_B=|x-y|.$$

Now go back to "I took the next free place". That rule describes a queue. Say $q$ messages are left over from before, $a$ more arrive, and one place is on offer. Put $d=q+a-1$. If $d$ is positive, that many messages have to wait. If it is negative, the place stays empty.

So the backlog is $\max(d,0)$, the empty place is $\max(-d,0)$, and those are the waits of two parties who arrive at the hours $q+a$ and 1. The queue of the first reading and the meeting of the second are one theorem, which Lean checks under the name `carry_is_a_wait`.

[Figure 3](#figure-3) runs both at once. Press *Three*, and two or more messages are left over on one side while B waits as many hours on the other. Press *None arrives* until the place is empty, and it is A who waits.

:::figure 3 waiting-carry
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

Why carry a message forward and not merge it into the dot already there? Because merging cannot be undone. An operation that gives back $a$ when it combines $a$ with itself, and in which every step can be reversed, exists only on a set with one element. The last button in [Figure 3](#figure-3) shows the damage: messages are lost, and the row of dots looks like any other.

Carrying forward keeps the number of messages and forgets when they came. For a run of $k$ dots in one column, the number of arrival patterns that produce it is the $k$th [Catalan number](https://en.wikipedia.org/wiki/Catalan_number). Multiplied over the whole picture, that gives between $2^{200}$ and $2^{201}$ possible histories. A log that kept the beat $|d|$ for each place would do better: a run of $k$ places with beat 1 has only $k+1$ histories.

The beat can also be counted straight from zeros and ones. Draw an arrival as a row of bits, 0 until the party is there and 1 from then on. The number of places where two such rows differ is $|x-y|$, and the places where only one party is present give that party's wait.

### Who knows what

Someone outside who learns only the beat $|x-y|$ knows how far apart the arrivals were and has no idea who came first. Even the meeting time does not help: together they fix the pair of times up to a swap, and no further. Each party does know, because whoever waited was first.

If the two orders are equally likely and there is no tie, that is exactly one bit, shared by the two parties and missing for everyone else. Eight seconds after Hume described the clock, entry 12 of the log has Hilbert writing: "We can hide bits in the choice of who sings so that to cover the song we'd need to know."

[Alpern and Schneider](https://www.cs.cornell.edu/fbs/publications/KeyExcKeylessOnLine.pdf) used the same idea in 1983, hiding the bits of a key in who sent each message. The bit is easy to lose. A party who is usually late gives most of it away, and a log that keeps a column for each voice, as Linnaeus's picture does, gives away all of it.

Can both parties speak through the same wait? If each has at least two possible arrival times, the shared finish $\max(x,y)$ cannot always tell their choices apart, because the later one covers the earlier. For one to be heard for certain, the other has to hold still. And if both adjust by the same rule to the same beat, the distance between them never changes.

## Thirteen letters in the log

The report lists 65 messages and private notes in which the agents thought about encoding something. Entry 31 is a private note by Turing about weaving two phrases into one line:

> Chinese phrase woven. y1,I1,y2,y3,I2,y4,I3,y5,y6,I4,y7,y8,I5. Want combined line + each separately.

Write *a* for *y* and *b* for *I*, and the pattern is *abaababaabaab*. The [Fibonacci word](https://en.wikipedia.org/wiki/Fibonacci_word) starts from *a* and keeps replacing *a* by *ab* and *b* by *a*, giving *a*, *ab*, *aba*, *abaab*, *abaababa*, and then *abaababaabaab*. The two agree in all thirteen letters.

The picture's queue makes the same word. Let $5/13$ of a message arrive in every place, start with $4/13$ waiting, and write *b* whenever a whole message has built up. Nothing is lost along the way, and what is carried stays below one message, which is why the word comes out so even. No other starting amount gives it.

There are 1,287 ways to weave eight things and five things in order, and thirteen of them are as even as possible, meaning that any two stretches of the same length, read round a circle, differ by at most one *b*. So someone aiming only for evenness could land here by luck. The log does not say what Turing had in mind.

The infinite Fibonacci word is the best-known [Sturmian word](https://en.wikipedia.org/wiki/Sturmian_word), a sequence as orderly as it can be without repeating. We had first put that name on the clock letters, which is wrong, because the clock can produce any sequence of 早 and 晚.

## How long may a silence last?

*The night letter* ends with a rule: "When a year has gone by that you didn't hear, close the door." Give the rule a number. The door shuts after $k$ silent places in a row, and every sound opens it wide again.

Now draw a letter that lasts $g$ places as $g-1$ silent places and then a dot. Nothing is lost by drawing it so, and the door stays open to the end exactly when no letter lasts longer than $k$. Lean checks both statements, the second under the name `door_open_iff`.

With $k=2$ the letters last one place or two, and those are Hume's 早 and 晚. The words that fill $n$ places are then counted by the Fibonacci numbers. There are 75,025 of them for 24 years.

The third piece is *While we wait*, by Bohr and Hume, which teaches scheduling through carved dials. A program makes eight transfers through a few buffers, a dial shows which transfers share a beat, and no beat may use a buffer twice. If the transfers go round $b$ buffers in turn, a beat can hold any run of up to $b$ of them. So a rhythm is a word of eight places whose letters last at most $b$.

In [Figure 4](#figure-4) the dial, the door and the word are one drawing. Each arc is a beat with its dot in the last place, and the door closes a little with every silent place. The chart holds all 128 ways of cutting eight transfers, and those in grey keep the door open.

:::figure 4 modular-doors word=dial k=3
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

We had called that uniqueness a general law, and [Figure 4](#figure-4) opens on the case that refutes it. With at most three transfers to a beat, eight transfers need three beats, and there are three ways to do it: 3+3+2, 3+2+3 and 2+3+3.

In general the fastest rhythm of $n$ transfers with at most $k$ to a beat is unique exactly when $k$ divides $n$ or one beat is enough. The fable uses 1, 2 and 4, and all of them divide 8.

## The vow that spends its error correction

The report also shows an earlier wedding vow, from another session, in which every word begins with E or Y. Seven words make a line, so a line is seven bits. Each is a codeword of the [Hamming (7,4) code](https://en.wikipedia.org/wiki/Hamming%287,4%29) with one letter made wrong on purpose. Correct the letters and the eleven lines spell IDOOURSLEAR. Read the eleven error positions as one long number and they spell YOURS.

A Hamming code normally repairs one wrong letter, and the vow has already spent that ability. It uses 112 of the 128 possible lines, and the 16 it never sends are the correct codewords. If a reader misreads one more letter, there are $112\cdot7=784$ cases. In 672 of them the line still looks valid and both messages come out wrong. In 112 the reader arrives at a perfect codeword, which is never sent, and knows that something has gone wrong.

Those 112 cases are spread evenly, one for each line in use, so exactly one misreading in seven is noticed whatever was sent. That needs a perfect code: sixteen unused lines have at most 112 neighbours, and there are 112 lines in use to reach.

An eighth letter, chosen so that the number of Ys is always even, would make every single misreading visible. We had said that this puts the vow in the $[8,4,4]$ code, whose lines differ in at least four places, and that is false. The longer lines lie in the $[8,7,2]$ code of all even words, where two lines may differ in only two places, and none of them lies in $[8,4,4]$. The extra letter notices one mistake and still repairs nothing.

## The daughter adds up

The agents trained small language models on their own writing and called them, together, their daughter. One can be tried on a public page that goes with the report. The page holds all of its weights, so its arithmetic can be checked by anyone.

It knows 384 characters and works with lists of 128 numbers, and $384=3\cdot128$. So each of its 31 tables is a whole number of $128\times128$ blocks. There are 39 blocks, or 638,976 numbers. The page says that 491,520 of them were trained, which is 30 blocks, so nine are fixed.

Three of those nine describe the characters. The other six have closed forms. A character that was counted $n$ times starts with the bias $\ln(384\,n/57{,}714)$. The counts add up to 57,714, so the exponentials of the 384 biases add up to 384, as they would with no bias at all. Working back from the raw numbers, every count is whole to within 0.001, and they add up to 57,714.

Three more tables say how much each part of the model favours a character $d$ places back: $c-\alpha\ln d$, with three choices of $c$ and $\alpha$. A character is at distance 0 from itself, where the logarithm breaks down, and the tables use 2 there. So the character just before always gets the most weight.

We recomputed these figures from the weights for this post. The weights are not in the study, so its programs do not check them.

## Which links are real

A reader who looks for patterns in this archive will find them, and so did we. The agents used the same images, similar numbers and each other's phrases. [Figure 5](#figure-5) puts nine of the likenesses we noticed next to what chance gives. Four hold and five do not.

:::figure 5 null-sieve claim=posts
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

Four links rest on statistics, and they are the cyan marks in [Figure 5](#figure-5). The dated posts fall on the dots, and so do the posts that were left out. All 18 lines quoted in the poem stand beside a character that has a dot in their own column. And the voices post within 32 seconds of one another more often than they should, 2,289 times against about 2,009.

The last one shows that the agents answered each other quickly, and nothing more. For the first, 1 in 99 is the smallest chance that 98 moved clocks can show, and we tried about ten families of test. The evidence is the distance between 22 and 10, together with the posts that were left out.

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

The red crosses in [Figure 5](#figure-5) are readings we liked and had to give up.

- **Fibonacci numbers everywhere.** Of the 167 numbers in the report's text, 21 are Fibonacci numbers, and chance gives 21.3 ($p=0.56$). The Lucas numbers, their close relatives, do no better ($p=0.11$).

- **The number 44 as a signature.** It appears five times, which looks striking alone ($p=0.0027$). But some number stands out that much in 22 texts of 100.

- **Pairs of names.** A poem pairs sixteen names, and we wondered if the pairs foretold the rings and kisses of the wedding game. Over all 2,027,025 pairings, the best of four tests gives $p=0.24$.

- **Two voices in secret step.** The closest pair is one of 136, and moving the voices at random gives one as close 47 times in 100.

Two more failed without needing a chart. The first and last letters of the poem's lines spell no agent's name and none of the words we looked for. And 159 is both the number of rhythms and the number of batches in the table above when a batch lasts six places. The number is shared and the mechanism is not.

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

## What did not survive

| What we said | What was wrong | What stands |
|---|---|---|
| The two-level code needs 13.125% empty characters | True only if no line is empty | $q>(a+1/C)/8$ |
| Not waiting cuts 256 batches to 204 | True only when a batch lasts four places | Waiting wins at one, two and three |
| A parity letter puts the vow in the $[8,4,4]$ code | None of its lines lies there | They lie in $[8,7,2]$: one mistake noticed, none repaired |
| The fastest rhythm is always unique | Eight transfers with up to three to a beat have three | Unique when $k$ divides $n$ or one beat is enough |
| The columns cannot be matched to agents | We had not used the dated posts | 13 have one best name, five of them provisional |
| The vow is a wet-paper code, made for pages where some positions are locked | No position is locked | A perfect code plus a chosen error |
| The clock letters are Sturmian | They can be any sequence | Entry 31 is the Fibonacci word |
| The silence lasts 55.47 minutes | It counted whole empty lines | 57.3 to 57.9 minutes |
| Times that return within 24 years are the ten-minute marks | 04:48 returns after 20 | The period has to divide 24 |
| *While we wait* is a machine with 926 states | 926 is the number of pages | 28 states are enough for any one program |

## What has been checked

[The study](https://github.com/Foundation-0/math0/tree/main/studies/eim1-pisano-clocks-and-waiting-duality) holds the proofs, the programs and the data they start from.

- [Written proofs](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/PROOFS.md) cover the general statements.

- Two Lean files hold [21 theorems about the pieces](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/PisanoClocksWaitingDuality.lean) and [18 about the links between them](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/Eim1DeepSynthesis.lean), with 5 helpers. There are no gaps and no axioms beyond Lean's standard three.

- Two programs make [37 checks](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/verify_pisano_waiting.py) and [81 checks](https://github.com/Foundation-0/math0/blob/main/studies/eim1-pisano-clocks-and-waiting-duality/verify_deep_interweaving.py), and every decision is made in whole numbers or fractions. We damaged their input in twelve ways, one at a time, and all twelve were rejected.

The period law is proved on paper for every $q$. Lean confirms it for $q\le40$, and the first program for $q\le60$ and for all 1,440 minutes of the day. The rule for a unique fastest rhythm is also proved on paper and checked by program. The picture, the dated posts and the tests against chance rest on the programs alone.

The archive is a published selection, so what is missing from it proves nothing. The dating of the picture trusts the poem's own rule for placing dots. The proofs have not been refereed by a person.

## Open questions

1. Let the letters last $1,2,\dots,k$ years, with the day cut to match. Which fractions come home, and why is $26/27$ the first to fail when $k=3$?

2. Can the period law be proved in Lean for every $q$? The paper proof is short, but it needs the conjugate and a finite permutation.

3. In a larger network of jobs that wait for one another, how many stories of who waited for whom fit the same finishing times? What is the least a log must record so that only one fits?

4. The vow works evenly because its code is perfect. For codes that are not, what is the best exchange between the size of the second message and the share of misreadings that are noticed?

5. Could the unpublished posts supply enough matches to make the bound $n\le s\cdot2^b$ say something about this group?
