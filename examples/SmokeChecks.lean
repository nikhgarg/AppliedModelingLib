import AppliedModelingLib
import AppliedModelingLib.Basic
import AppliedModelingLib.Foundations.Graph
import AppliedModelingLib.Foundations.Optimization
import AppliedModelingLib.Foundations.Probability.Gaussian
import AppliedModelingLib.Foundations.Probability.MDP
import AppliedModelingLib.MechanismDesign.Auctions
import AppliedModelingLib.Applications.RecommenderSystems.PolicyAveraging
import AppliedModelingLib.Markets.Matching
import AppliedModelingLib.Algorithms.Online
import AppliedModelingLib.SocialChoice.FairDivision
import AppliedModelingLib.Learning.Bandits.ThompsonSampling

-- Every declaration below comes from the reusable library.
section
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Auction.postedPrice_const_revenue_eq_singlePriceRevenue
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Auction.postedPrice_truthful
  #guard_msgs(drop info) in
  #check AppliedModelingLib.measureProb_mono
  #guard_msgs(drop info) in
  #check AppliedModelingLib.measureProb_lt_of_imp_of_residual_ne_zero
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Math.TendsToZero_of_eventually_abs_le_inv
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Math.TendsToZero_of_eventually_abs_le_inv_sqrt
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Math.AsymptoticEquivalent.eventually_sandwich_of_pos_right
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.UpperBoundCertificate.isMaximizerOn
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.LowerBoundCertificate.isMinimizerOn
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.exists_isMaximizerOn_of_finite_code
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.exists_isMinimizerOn_of_finite_code
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.isMaximizerOn_of_reachable_nonincreasing
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.isMinimizerOn_of_reachable_nondecreasing
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.StandardMaxLP.weak_duality
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.StandardMaxLPCertificate.isMaximizerOn
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Optimization.UpperBoundApproximationCertificate.scaled_benchmark_le_achieved
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Decision.RandomizedUpperPayoffCertificate.not_forall_input_bound_lt_randomized_payoff
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianPriorSignal.posteriorMean_eq_weightedAverage
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianPriorSignal.posteriorMean_mono
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.StandardGaussianCDFAPI.normalCDF_mono
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.StandardGaussianCDFAPI.thresholdPassProb_le_of_mean_le_same_scale
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.StandardGaussianCDFAPI.thresholdPassProb_affineImage_pos
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianPriorSignal.threshold_le_posteriorMeanOfSignalWithNoiseMean_iff
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianPriorSignal.thresholdPassProb_posteriorMeanRawSignalScaleLaw
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianSignalFamily.posteriorVariance_le_priorVar
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianSignalFamily.posteriorMeanVariance_nonneg
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianSignalFamily.posteriorMeanLaw
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianSignalFamily.posteriorMean_eq_weighted_sum
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianOffsetSignalFamily.posteriorMean_eq_weighted_sum
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianOffsetSignalFamily.posteriorMeanLaw
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.StandardGaussianCDFAPI.mixtureTailMass_antitone_threshold
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.StandardGaussianCDFAPI.MixtureThresholdCertificate.capacity_nonneg
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianHazardCertificate.normalDensity_div_normalTail_eq_hazard_div_scale
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianHazardCertificate.normalUpperTailMean_mono_threshold
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.GaussianHazardCertificate.mixtureUpperTailMean_mul_tailMass_eq_numerator
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.finiteMGF_pos
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.finiteLogMGF_zero
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.FiniteRatingLDPModel.rateFunction
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.ExponentialRateCertificate.hasExpUpperBoundWithConst_of_lt
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.ExponentialRateCertificate.hasExpLowerBoundWithConst_of_gt
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.HasExpLowerBoundWithConst.weaken_rate
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.HasExpUpperBoundWithConst.weaken_rate
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.finite_weighted_sum_hasExpUpperBoundWithConst
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.finite_weighted_sum_hasExpUpperBoundWithConst_of_rate_certificates
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.finite_weighted_sum_hasExpLowerBoundWithConst_of_component
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.finite_weighted_sum_hasExpLowerBoundWithConst_of_rate_certificate_component
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.PairwiseErrorUpperBoundCertificate.aggregateError_hasExpUpperBoundWithConst
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.PairwiseErrorRateCertificate.aggregateError_hasExpUpperBoundWithConst_of_lt
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.PairwiseErrorRateCertificate.aggregateError_hasExpLowerBoundWithConst_of_component_gt
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.TopKExpectationOracle.marginalTopK
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.TopKExpectationOracle.ScaledMarginalLimitCertificate.eventually_marginal_sandwich
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.TopKExpectationOracle.ScaledMarginalLimitCertificate.marginal_lt_of_scaled_gap
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.TopKExpectationOracle.ScaledMarginalLimitCertificate.eventually_same_count_marginal_lt_of_weight_gap
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.lowerCDFMass_eq_cdf
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.upperTailMass_eq_one_sub_cdf
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.upperTailMass_antitone
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.UpperTailThresholdCertificate.lowerCDFMass_eq_one_sub_capacity
  #guard_msgs(drop info) in
  #check AppliedModelingLib.Probability.UpperTailThresholdCertificate.capacity_antitone_threshold

end
