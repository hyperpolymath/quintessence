# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# asserted invented facts about the function's own results.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@post` refuted on `Falsify.FalseProof.f/1`

defmodule Falsify.FalseProof do
  use Quintessence.Face, layer: :a
  # f(0) = -3 and f(1) = f(0) + 10 = 7, so this @post is FALSE at n = 1.
  @pre spec(n >= 0 and n <= 1)
  @measure spec(n)
  @post spec(result >= 10 or result < 0)
  def f(n) do
    if n == 0 do
      -3
    else
      f(n - 1) + 10
    end
  end
end
