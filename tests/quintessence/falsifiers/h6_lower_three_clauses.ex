# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded only the last of the three clauses.
#
# expect-exit: 1
# expect: [Q-207]
# expect: a function of 3 clauses

defmodule Falsify.LastClause do
  use Quintessence.Face, layer: :a
  @post spec(result == 2)
  def m(0), do: 1
  def m(1), do: 1
  def m(x), do: 2
end
