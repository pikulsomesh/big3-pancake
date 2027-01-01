#!/bin/bash
# usage: t.sh <program>; two processes
(for d in 8 9 10 11 12; do $1 rnd $d 50 5 60000 0.5 $d; done) > out/a.txt &
(for k in 4 5 6; do $1 mon 1$k 40 5 60000 0.5 5 $k; done; $1 mon 20 40 5 60000 0.5 7 5; $1 mon 21 40 5 60000 0.5 9 5; $1 mon 22 40 5 60000 0.5 3 9) > out/b.txt
wait
