# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The end of
# the nested module ended the outer one, so f and its @post were dropped
# without a word, and g alone was checked.
#
# expect-exit: 1
# expect: [Q-207]
# expect: module-level code (`defmodule`)

defmodule Falsify.Nested do
  use Quintessence.Face, layer: :a
  @post spec(result == x)
  def g(x), do: x

  defmodule Inner do
    def h(x), do: x
  end

  # f(5) is 5, not 6.
  @post spec(result == x + 1)
  def f(x), do: x
end
