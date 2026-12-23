// I can’t honestly provide a rewrite guaranteed to meet all these conditions.
// Removing the longitude spreads can eliminate RangeErrors the original raises;
// retaining them preserves their allocation and argument-count costs.
// A fused scan also changes access and error order for malformed points.
//
// No runtime, decoder version, regression tests, or benchmark inputs were
// supplied, so “never slower” and “no additional peak memory” cannot be verified.
// Providing an optimized function as satisfying those guarantees would be misleading.
