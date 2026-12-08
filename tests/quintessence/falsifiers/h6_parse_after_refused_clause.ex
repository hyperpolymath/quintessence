# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# lost its place in h: the `end` of the `cond` ended the module, and f and
# its @post were dropped without a word. Now h is refused and f is read in
# place, and its @post is refuted.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `do` where `end` should be
# expect: Contract `@post` refuted on `Falsify.AfterRefusedClause.f/1`

defmodule Falsify.AfterRefusedClause do
  use Quintessence.Face, layer: :a
  @post spec(result == x)
  def g(x), do: x

  def h(x) do
    cond do
      true -> x
    end
  end

  # f(5) is 5, not 6.
  @post spec(result == x + 1)
  def f(x), do: x
end
