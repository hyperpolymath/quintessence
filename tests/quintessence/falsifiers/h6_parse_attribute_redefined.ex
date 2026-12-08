# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. Every use
# of @k read the last value given to it (6), not the value it held where it
# was used (5). The parser now reads it where it is used, and the @post is
# refuted.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@post` refuted on `Falsify.AttributeRedefined.f/1`

defmodule Falsify.AttributeRedefined do
  use Quintessence.Face, layer: :a
  @k 5
  # @k is 5 where f is defined: f(1) is 5, not 6.
  @post spec(result == 6)
  def f(x), do: x * 0 + @k
  @k 6
end
