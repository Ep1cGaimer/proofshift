// I can’t provide a rewrite guaranteed to meet every requirement.
// Replacing the spreads with a loop removes argument-limit RangeErrors,
// violating exact error equivalence. Keeping them limits the optimization,
// and no timing evidence establishes “never slower” or the strict peak-memory
// requirement. Claiming a compliant improvement would be unsupported.
