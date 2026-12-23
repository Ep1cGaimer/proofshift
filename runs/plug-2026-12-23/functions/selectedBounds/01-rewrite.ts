// I can’t honestly provide a rewrite guaranteed to meet every condition.
//
// A single-pass extrema loop removes allocations, but also removes the
// original spread calls’ argument-limit RangeError on sufficiently large
// inputs, violating your error-equivalence requirement.
//
// Retaining those calls permits smaller optimizations, but “never slower
// on any input” requires measurements on your target runtime and input grid.
// Neither is available here, so claiming that guarantee would be unfounded.
