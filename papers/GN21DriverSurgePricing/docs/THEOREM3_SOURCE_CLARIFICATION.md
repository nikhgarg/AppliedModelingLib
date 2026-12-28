# Theorem 3 in Driver Surge Pricing

**Proof correction.** The conclusion is unchanged. The proof needs one price schedule that a driver cannot improve on by changing policies.

The platform chooses two earnings targets. The non-surge target is nonnegative and the surge target is higher. Theorem 3 gives prices for which the driver maximizes earnings by taking every surge trip and taking non-surge trips below a cutoff. When the ratio of the targets exceeds the paper’s threshold, accepting every trip is uniquely optimal up to events of probability zero.

## Printed proof route

The printed Lemma 9 fixes a non-surge policy before it selects a feasible surge
price ratio. Its conclusion therefore has the form “for each policy, there is
a feasible ratio.” The subsequent Theorem 3 argument needs the stronger
conclusion that one chosen ratio works against every policy. The price supplied for one policy might fail for another.

## Direct proof

A direct proof selects one structured price before the optimality comparison
and splits the target-rate range into two cases. Above an explicit threshold,
the fixed-price Bellman comparison gives accept-all. At or below that threshold,
the non-surge cutoff is zero (the empty non-surge policy) and the driver takes
every surge trip. The two statewise inequalities give optimality. The
paper's cutoff domain includes zero and permits the required sign of the
non-surge adjustment.

For each fixed alternative policy the [long-run comparison](../CalendarResults.lean#L448) holds with probability one from either initial state. It uses nonnegative target earnings in the non-surge state and finite expected trip lengths.
