# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The
# non-interference check read only the first arm of the case expression.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `Falsify.TiniCase.tag/2` is refused
# expect: this `case` expression

defmodule Falsify.TiniCase do
  use Quintessence.Face, layer: :a
  @secret [key: :confidential, nonce: :public]
  def tag(key, nonce) do
    case key do
      0 -> nonce
      _ -> nonce + 1
    end
  end
end
