# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read the clauses as two functions, and the @post was checked against the
# second clause alone.
#
# expect-exit: 1
# expect: [Q-207]
# expect: clauses split by another definition or by a contract

defmodule Falsify.SplitClauses do
  use Quintessence.Face, layer: :a
  # Elixir runs both clauses as one function: f(0) is 1, not 0.
  def f(0), do: 1
  @post spec(result == 0)
  def f(n), do: n * 0
end
