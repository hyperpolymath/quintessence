# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The lexer
# dropped the character ! in the @post.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `Falsify.BangPost.f/1` is refused
# expect: the character `!`

defmodule Falsify.BangPost do
  use Quintessence.Face, layer: :a
  # The post `!(result >= 0)` is false at f(1) = 1.
  @post spec(!(result >= 0))
  def f(x) do
    x * x
  end
end
