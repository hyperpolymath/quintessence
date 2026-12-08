# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read x > 0 || false as false.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the operator `||`

defmodule Falsify.BarBar do
  use Quintessence.Face, layer: :a
  # f(1) is true; the post claims false.
  @post spec(result == false)
  def f(x) do
    x > 0 || false
  end
end
