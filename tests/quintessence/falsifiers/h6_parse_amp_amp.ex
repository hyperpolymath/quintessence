# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The lexer
# dropped the characters &&, and the engine read the body as its last
# expression, true.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the character `&`

defmodule Falsify.AmpAmp do
  use Quintessence.Face, layer: :a
  # f(-1) is false; the post claims true.
  @post spec(result == true)
  def f(x) do
    x > 0 && true
  end
end
