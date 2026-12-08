# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The lexer
# dropped the character !.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the character `!`

defmodule Falsify.Bang do
  use Quintessence.Face, layer: :a
  # f(1) is false; the post claims true.
  @post spec(result == (x > 0))
  def f(x) do
    !(x > 0)
  end
end
