module

public import SelectedAnalysis.W2Mertens
public import SelectedAnalysis.W2PrimeWords
public import SelectedAnalysis.W2GaussianMoments

@[expose] public section

#check SelectedEnergy.Mertens.prime_mertens
#print axioms SelectedEnergy.Mertens.prime_mertens
#check W2PrimeWords.diag_balanced
#print axioms W2PrimeWords.diag_balanced
#check W2PrimeWords.time_to_balanced
#print axioms W2PrimeWords.time_to_balanced
#check W2PrimeWords.balanced_degree_mismatch
#print axioms W2PrimeWords.balanced_degree_mismatch
#check SelectedEnergy.W2GaussianMoments.even_moment
#print axioms SelectedEnergy.W2GaussianMoments.even_moment
