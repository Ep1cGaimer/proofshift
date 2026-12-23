// I can't provide a rewrite with the stated guarantees.
// Removing map/flatMap intermediates can improve typical performance,
// but changes observable behavior for array subclasses, overridden methods,
// getters, or proxies. Even for ordinary arrays, no measurements supplied
// establish that a replacement is never slower or uses no extra peak memory
// on every required input. Claiming those guarantees would be unsupported.
