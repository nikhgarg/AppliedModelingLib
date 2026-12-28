import AppliedModelingLib.Foundations.Probability.Gaussian

open AppliedModelingLib.Probability

-- In this Gaussian model, a higher signal gives a weakly higher posterior mean.
example (model : GaussianPriorSignal) {low high : ℝ} (ordered : low ≤ high) :
    model.posteriorMean low ≤ model.posteriorMean high :=
  model.posteriorMean_mono ordered
