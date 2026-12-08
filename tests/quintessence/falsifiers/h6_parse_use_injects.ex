# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# does not run `use`, whose `__using__` here adds a clause f(0) before the
# clause written below it.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `use Falsify.Injector` (the code its `__using__` adds)

defmodule Falsify.Injector do
  defmacro __using__(_opts) do
    quote do
      def f(0), do: 1
    end
  end
end

defmodule Falsify.UseInjects do
  use Quintessence.Face, layer: :a
  use Falsify.Injector
  # The added clause comes first: f(0) is 1, not 0.
  @post spec(result == x)
  def f(x), do: x
end
