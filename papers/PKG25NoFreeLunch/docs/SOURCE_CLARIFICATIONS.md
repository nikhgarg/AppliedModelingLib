# Source Clarifications: A No Free Lunch Theorem for Human-AI Collaboration

**Two additional assumptions (very minor).** The first concerns ties in the observation after Definition 5. The second concerns a converse added when the theorem is restated in the proof section. The forward implication in Theorem 1 is unchanged.

## Strict correctness and half-ties

- **Strict accuracy dominance from a positive-mass correct/incorrect point →
  strict pointwise comparison away from conditional half-ties.** When the
  conditional probability of label 1 is 1/2, both labels have equal expected
  correctness. The checked pointwise comparison gives the strict gap
  $|2\eta-1|$ when the conditional probability $\eta$ differs from 1/2.
- A calibrated example has inputs $a,b$ of probability 1/2 each, conditional
  label probabilities $1/2,0$, predictions $(1/2,0)$ for the first agent and
  $(1/4,1/4)$ for the second. Under the paper's half-tie rounding convention,
  the agents differ in correctness at $a$ but each has accuracy $3/4$.

## Proof-section restatement and boundary predictions

- **Endpoint condition for the converse.** The rule must also follow the same agent at predictions of 0 and 1. The later proof-section restatement's interior condition
  does not constrain the strategy at probabilities 0 and 1. The main numbered
  theorem states the forward implication.
- With one agent, a strategy that rounds the prediction in $(0,1)$ but returns
  1 at 0 and 0 at 1 satisfies the restated interior condition. In a setting
  with $Y=0$ and calibrated prediction 0, its accuracy is 0 while the agent's
  is 1. Thus that strategy is not reliable.

## Loss, correctness, and calibration

- **Opening “accuracy” $\mathbb E[|\widehat Y(X)-Y|]$ → zero-one loss.**
  Expected correctness is its complement $1-\mathbb E[|\widehat Y(X)-Y|]$.
- **Calibration.** The event form avoids conditioning on a prediction value of probability zero.

## Mixtures and finite partitions

- **Proposition 6 component-$m$ sampling weight $\lambda_\ell$ →
  $\lambda_m$.** The component's joint law and accuracy equations use the
  same simplex weight.
- **Undefined label-frequency quotient on a null partition cell → zero**
  in the finite predictor-realization construction used by Lemma 8 and
  Proposition 9. This fills an otherwise undefined branch.

## Proposition 9's two settings

- **First setting's “small positive” $\epsilon$ → $0<\epsilon<1/2$** to
  keep the constructed prediction profiles interior.
- **Second setting's free-index denominator →
  $2+\sum_j[p_j/(1-p_j)+(1-q_j)/q_j]$**, where $p,q$ are the compared
  interior prediction profiles. Both odds families must be summed to define
  the normalized finite probability law.

- **Proposition 9 mixture “sufficiently close to one” → weights $7/8$ and
  $1/8$**, which satisfy its strict comparison.
