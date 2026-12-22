# Fleet: invented C++ and Java

PathFinder has no C++ and no Java, so these ten functions were written for Night Lemma, to have something slow to test
the two adapters on. Each one is slow in a way that is common in real code: a scan for every item, a window or a prefix
added up again every time, a list sorted inside a loop, a value worked out again in every pass.

**A speedup here shows that the tool works on C++ and Java. It says nothing about how much real C++ or Java code would
gain**, because the slowness was put there on purpose. The data is random and invented (`data/cases.py`).
