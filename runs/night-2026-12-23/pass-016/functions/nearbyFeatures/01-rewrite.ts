// No rewrite can honestly be guaranteed to satisfy all these requirements.
// The original already makes one pass, without temporary lists or repeated scans.
// Its remaining work is in feature() and polyline.decode().
//
// Replacing map with a loop can change sparse-array and overridden-map behavior.
// Inlining feature() might help, but cannot guarantee lower runtime and peak
// memory on every input, especially empty and tiny arrays.
//
// A verified optimization requires the actual dependency version, runtime,
// regression suite, and benchmark inputs; none are available here.
