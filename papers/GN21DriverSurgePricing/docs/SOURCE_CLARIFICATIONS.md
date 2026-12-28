# Driver Surge Pricing

**Proof correction in Theorem 3.** The driver can change which trips to accept after seeing the prices. The proof therefore needs prices that work against every alternative policy. The [direct proof](THEOREM3_SOURCE_CLARIFICATION.md#direct-proof) fixes them first.

## Long-run earnings and time shares

**Source clarification for Lemma 1.** A driver who never accepts a trip in one state earns zero in that state. Conditioning on an accepted trip would divide by zero. The proof computes the total payout and time directly, then recovers the conditional formulas when both states have positive acceptance probability.

For each fixed policy and either initial state, [Lemma 1](../CalendarResults.lean#L184) gives almost sure convergence of the driver's hourly earnings. [Lemma 2](../CalendarResults.lean#L258) computes the probability of switching states over a given time. [Lemma 3](../CalendarResults.lean#L299) gives the long-run shares of time spent in each state. The expectations used for trip durations and payouts must be finite.

## Single-state payouts

**Source clarification for Theorem 1 and Lemma 4.** The threshold argument treats trip payouts as nonnegative and expected payouts and trip lengths as finite. A driver compares the payment from a trip with the earnings forgone while taking it. The proposition in Section 3.1 covers affine prices.

## Policy domain and endpoint regularity

**Source clarification for Lemma 5.** The paper describes a policy by an open, measurable set of trip lengths. The proof uses continuity for arbitrary policy sets, including when two endpoints meet and an interval disappears. The condition on the shape of the driver’s response applies to every policy with near-optimal earnings. In the quasiconvex and quasiconcave cases the proof also compares the response at zero.

## Endpoint derivatives

**Formalization gap in Lemma 6.** Suppose a driver takes trips lasting 5–10 minutes and 20–30 minutes. The paper varies one endpoint, say 10 minutes, while holding the other range fixed. The [checked formula](../PaperInterface.lean#L325) varies the endpoint when the driver accepts only one range. The extension to several ranges is open.

**Additional assumptions for Lemmas 6, 9 and 10.** The proof integrates the payout, duration and switching probability against the trip-length density. The weighted terms must be integrable and continuous at the moving endpoint. Whether all these assumptions are necessary remains open. Lemma 6 gives the derivative even if the density there is zero.

## Non-surge derivative

**Formalization gap in Lemma 10.** The [non-surge derivative statement](../PaperInterface.lean#L429) covers one acceptance interval under the [endpoint assumptions](#endpoint-derivatives). An extension to multiple intervals remains open.

**Source clarification.** The paper compares strict signs where trip lengths have positive density. At zero density, extending an acceptance interval can have zero first-order effect on earnings.

## Surge price interval

**Formalization gap in Lemma 9.** The [surge comparison](../PaperInterface.lean#L391) takes a price ratio satisfying the displayed bounds as an input. It does not prove that such a ratio exists for every choice of the model parameters. The proof varies a single interval at an endpoint with positive density and uses the [continuity conditions in Lemma 6](#endpoint-derivatives). It assumes a nonnegative surge adjustment and bounds on time and switching when the driver takes every trip.

## Two optimal cutoffs

**Source clarification for Theorem 2.** With multiplicative prices, the comparison is between accepting every trip and one optimal policy that rejects some trips in both states. Both cutoffs are positive and finite. In the [checked example](../CalendarResults.lean#L74), the driver accepts trips shorter than 2 outside surge hours and trips longer than 2 during surge hours.

**A stronger property of this example.** Start with a driver who accepts every trip. The driver can earn more by changing only which trips they take outside surge hours. Changing only which trips they take during surge hours also raises earnings. The theorem needs only the joint optimum.

Theorem 2 also describes how the optimal policy changes when prices include a fixed fee or discount. Those cases use the [two-state conditions in Theorem 4](#policies-in-the-two-states).

## Theorem 3 proof route

**Source clarification.** The target earnings rate outside surge is nonnegative. Zero is allowed. The surge target is strictly higher.

**Proof correction.** The price in Lemma 9 may depend on the non-surge policy. The [direct proof](THEOREM3_SOURCE_CLARIFICATION.md#direct-proof) constructs one price schedule before the driver chooses a policy. The [long-run comparison](../CalendarResults.lean#L448) holds almost surely for each fixed alternative policy and either initial state.

## Policies in the two states

**Notation correction in Theorem 4.** Both affine cases under “Surge state” describe $\sigma_2$, the surge policy, although the formulas print $\sigma_1$. The non-surge cases describe $\sigma_1$.

**Additional assumption.** The [proof](../ProofInterface.lean#L328) requires a listed price or derivative condition in each state to prove the policy forms. It remains open whether a condition on just one state suffices for that state’s conclusion.

**Source clarification.** To apply the paper’s continuity condition, vary the policy in one state while holding the other fixed.
