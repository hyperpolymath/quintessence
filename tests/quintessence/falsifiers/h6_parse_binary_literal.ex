# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# kept only the size of the binary literal.
#
# expect-exit: 1
# expect: [Q-207]
# expect: a binary literal other than

defmodule Falsify.BinLit do
  use Quintessence.Face, layer: :a
  # <<x::8>> is <<0>> only when x is 0 (mod 256): f(1) is false.
  @post spec(result == true)
  def f(x) do
    <<x::8>> == <<0>>
  end
end
