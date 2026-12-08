# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61 Z3 proved the
# false @post of this file; cvc5 stopped with an error, so the run failed with
# Q-503. The match pattern is now refused.
#
# expect-exit: 1
# expect: [Q-207]
# expect: a pattern on the left of `=`

defmodule Falsify.MatchShadow do
  use Quintessence.Face, layer: :a
  # f(1, %{a: 2}) returns 2, not 1.
  @post spec(result == n)
  def f(n, m) do
    %{a: n} = m
    n
  end
end
