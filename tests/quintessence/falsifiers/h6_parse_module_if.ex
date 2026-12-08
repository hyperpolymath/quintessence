# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# took the f inside `if false do ... end`, which Elixir never defines, and
# the end of that block ended the module, so the real f was dropped.
#
# expect-exit: 1
# expect: [Q-207]
# expect: module-level code (`if`)

defmodule Falsify.ModuleIf do
  use Quintessence.Face, layer: :a

  if false do
    @post spec(result == 0)
    def f(x), do: x * 0
  end

  # The f Elixir defines: f(5) is 5, not 0.
  @post spec(result == 0)
  def f(x), do: x
end
