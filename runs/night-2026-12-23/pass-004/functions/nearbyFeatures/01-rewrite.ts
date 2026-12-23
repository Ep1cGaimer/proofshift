// No rewrite can honestly be guaranteed to meet these requirements
// from the supplied code alone. The benchmark inputs, regression tests,
// runtime, and @mapbox/polyline version are missing.
//
// Replacing map with a loop can change sparse-array and custom-map
// behavior. Caching decoded coordinates can change object identity and
// memory use. Inlining feature may already be performed by the runtime,
// so it does not guarantee a speedup.
//
// Without measurements, claiming no slowdown or peak-memory increase
// on every input would be unsupported.
