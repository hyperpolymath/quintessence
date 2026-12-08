# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read an integer of more than 64 bits as 0.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the integer `18446744073709551616`, which does not fit in 64 bits

defmodule Falsify.BigLit do
  use Quintessence.Face, layer: :a
  # f(0) is 18446744073709551616, not 0.
  @post spec(result == x)
  def f(x) do
    x + 18446744073709551616
  end
end
