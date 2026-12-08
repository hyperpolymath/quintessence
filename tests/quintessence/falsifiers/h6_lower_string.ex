# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded the string literal as the integer 0.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `Falsify.Str.s/1` is refused, not approximated

defmodule Falsify.Str do
  use Quintessence.Face, layer: :a
  @post spec(result == 0)
  def s(x), do: "hello"
end
