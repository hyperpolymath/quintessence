# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read `cond do ... end` as the name `cond`, here the parameter. With no
# parameter of that name the solver failed on an unknown constant, and that
# was reported as a refuted @post (Q-501).
#
# expect-exit: 1
# expect: [Q-207]
# expect: `do` where `end` should be

defmodule Falsify.Cond do
  use Quintessence.Face, layer: :a
  # `cond do ... end` is the special form, whatever the parameter is called:
  # f(5) is 1, not 5.
  @post spec(result == cond)
  def f(cond) do
    cond do
      true -> 1
    end
  end
end
