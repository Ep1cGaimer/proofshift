// I can’t honestly provide a rewrite guaranteed to meet every constraint.
// Removing the spreads changes RangeError behavior on sufficiently large inputs.
// Retaining them limits the optimization, and no rewrite can be certified
// “never slower” without the target runtime, dependency version, and benchmarks.
// The supplied timing alone cannot establish that guarantee.
