// I can’t provide a rewrite that honestly guarantees all these requirements.
// Runtime timings and peak memory depend on the JavaScript engine and cannot
// be guaranteed never to regress on any input.
//
// Replacing the spreads with a loop also changes observable behavior:
// sufficiently large decoded arrays make the original throw RangeError,
// whereas an ordinary loop returns bounds.
//
// A meaningful optimization needs a specified runtime, benchmark inputs,
// and an explicit decision about preserving spread-limit errors.
