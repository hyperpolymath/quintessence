-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)
--
-- WP-28 skeleton: the call rule of Layer A and the statement of its soundness.
--
-- Status: open. This module gives the definitions and states the theorem
-- `Composition` and the lemma `Simulation` as types. It proves neither. It
-- proves one small lemma (`no-err`) so that the definitions are used once.
-- It has no postulate and no hole, so `agda --safe` checks it.
--
-- The brief that scopes the work is docs/plan/WP-28-BRIEF.adoc. The proof
-- session proves `Composition`, or changes the statement and says why.

{-# OPTIONS --safe --without-K #-}

module Quintessence.LayerA.CallRule where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc) renaming (_<_ to _<ℕ_)
open import Data.Integer using (ℤ; +_) renaming (_≤_ to _≤ℤ_; _<_ to _<ℤ_)
open import Data.Fin using (Fin)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Data.Product using (Σ; _×_; _,_; ∃-syntax)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

------------------------------------------------------------------------
-- The language: the part of Layer A that the call rule concerns.

record Language : Set₁ where
  field
    V      : Set                                  -- runtime values
    truthy : V → Bool                             -- `false` and `nil` are falsy
    Prim   : ℕ → Set                              -- primitive operators, by arity
    apply  : ∀ {k} → Prim k → Vec V k → Maybe V   -- `nothing`: the BEAM raises
    FName  : Set                                  -- the functions of one module
    _≟_    : (f g : FName) → Dec (f ≡ g)
    arity  : FName → ℕ

module Semantics (L : Language) where
  open Language L

  -- Expressions over n variables, de Bruijn style. The one `case` shape that
  -- Layer A encodes (`[] -> a` then `[_ | t] -> b`) is `if′` on a primitive
  -- `is_nil`, with `let′` of the primitive `tl` in the second branch.
  data Expr (n : ℕ) : Set where
    var  : Fin n → Expr n
    lit  : V → Expr n
    prim : ∀ {k} → Prim k → Vec (Expr n) k → Expr n
    if′  : Expr n → Expr n → Expr n → Expr n
    let′ : Expr n → Expr (suc n) → Expr n
    call : (g : FName) → Vec (Expr n) (arity g) → Expr n

  -- How a run stops early. `raise` is a BEAM exception, which Layer A does
  -- not exclude (a zero divisor). `err` occurs in the spec semantics only:
  -- a call whose `@pre`, measure or rank check fails.
  data Abrupt : Set where
    raise err : Abrupt

  data Outcome (A : Set) : Set where
    val  : A → Outcome A
    stop : Abrupt → Outcome A

  record Program : Set where
    field
      body : (f : FName) → Expr (arity f)

  record Contracts : Set₁ where
    field
      Pre     : (f : FName) → Vec V (arity f) → Set
      pre?    : ∀ f vs → Dec (Pre f vs)
      Post    : (f : FName) → Vec V (arity f) → V → Set
      measure : (f : FName) → Vec V (arity f) → ℤ
      rank    : FName → ℕ    -- a call to another function must go to a lower rank

  -- The fact ledger (owner ruling of 2026-12-07: built with the call rule).
  -- Every fact in an obligation is made with one of these provenances, and
  -- the warrant lists them per obligation. In `Spec.Sem` below, a
  -- `callee-post` fact is the premise `Post g vs v` of `s-call-val`, which
  -- `Composition` justifies. A `lemma` fact is a claim about `apply`; it is
  -- ASSUMED until proved.
  data Provenance (LemmaName : Set) : Set where
    caller-pre  : Provenance LemmaName              -- `@pre` of the function under check
    callee-post : FName → ℕ → Provenance LemmaName  -- `@post` of the callee at call site i
    lemma       : LemmaName → Provenance LemmaName  -- a named domain lemma

  ----------------------------------------------------------------------
  -- Concrete semantics: what the BEAM does. Big-step, so a run that does
  -- not terminate has no derivation.

  module Concrete (P : Program) where
    open Program P

    infix 4 _⊢_⇓_ _⊢_⇓*_

    data _⊢_⇓_  : ∀ {n} → Vec V n → Expr n → Outcome V → Set
    data _⊢_⇓*_ : ∀ {n k} → Vec V n → Vec (Expr n) k → Outcome (Vec V k) → Set

    data _⊢_⇓_ where
      e-var        : ∀ {n} {ρ : Vec V n} i → ρ ⊢ var i ⇓ val (lookup ρ i)
      e-lit        : ∀ {n} {ρ : Vec V n} v → ρ ⊢ lit v ⇓ val v
      e-prim       : ∀ {n k} {ρ : Vec V n} {p : Prim k} {es vs v} →
                     ρ ⊢ es ⇓* val vs → apply p vs ≡ just v → ρ ⊢ prim p es ⇓ val v
      e-prim-raise : ∀ {n k} {ρ : Vec V n} {p : Prim k} {es vs} →
                     ρ ⊢ es ⇓* val vs → apply p vs ≡ nothing → ρ ⊢ prim p es ⇓ stop raise
      e-prim-stop  : ∀ {n k} {ρ : Vec V n} {p : Prim k} {es s} →
                     ρ ⊢ es ⇓* stop s → ρ ⊢ prim p es ⇓ stop s
      e-if-true    : ∀ {n} {ρ : Vec V n} {c a b v o} →
                     ρ ⊢ c ⇓ val v → truthy v ≡ true → ρ ⊢ a ⇓ o → ρ ⊢ if′ c a b ⇓ o
      e-if-false   : ∀ {n} {ρ : Vec V n} {c a b v o} →
                     ρ ⊢ c ⇓ val v → truthy v ≡ false → ρ ⊢ b ⇓ o → ρ ⊢ if′ c a b ⇓ o
      e-if-stop    : ∀ {n} {ρ : Vec V n} {c a b s} →
                     ρ ⊢ c ⇓ stop s → ρ ⊢ if′ c a b ⇓ stop s
      e-let-val    : ∀ {n} {ρ : Vec V n} {e b v o} →
                     ρ ⊢ e ⇓ val v → (v ∷ ρ) ⊢ b ⇓ o → ρ ⊢ let′ e b ⇓ o
      e-let-stop   : ∀ {n} {ρ : Vec V n} {e b s} →
                     ρ ⊢ e ⇓ stop s → ρ ⊢ let′ e b ⇓ stop s
      e-call       : ∀ {n} {ρ : Vec V n} {g es vs o} →
                     ρ ⊢ es ⇓* val vs → vs ⊢ body g ⇓ o → ρ ⊢ call g es ⇓ o
      e-call-stop  : ∀ {n} {ρ : Vec V n} {g es s} →
                     ρ ⊢ es ⇓* stop s → ρ ⊢ call g es ⇓ stop s

    -- Arguments run left to right; the first that stops stops the call.
    data _⊢_⇓*_ where
      a-nil   : ∀ {n} {ρ : Vec V n} → ρ ⊢ [] ⇓* val []
      a-cons  : ∀ {n k} {ρ : Vec V n} {e v} {es : Vec (Expr n) k} {vs} →
                ρ ⊢ e ⇓ val v → ρ ⊢ es ⇓* val vs → ρ ⊢ e ∷ es ⇓* val (v ∷ vs)
      a-stop₁ : ∀ {n k} {ρ : Vec V n} {e s} {es : Vec (Expr n) k} →
                ρ ⊢ e ⇓ stop s → ρ ⊢ e ∷ es ⇓* stop s
      a-stop₂ : ∀ {n k} {ρ : Vec V n} {e v s} {es : Vec (Expr n) k} →
                ρ ⊢ e ⇓ val v → ρ ⊢ es ⇓* stop s → ρ ⊢ e ∷ es ⇓* stop s

    -- A concrete run never ends in `err`.
    no-err  : ∀ {n} {ρ : Vec V n} {e} → ¬ (ρ ⊢ e ⇓ stop err)
    no-err* : ∀ {n k} {ρ : Vec V n} {es : Vec (Expr n) k} → ¬ (ρ ⊢ es ⇓* stop err)
    no-err (e-prim-stop d)    = no-err* d
    no-err (e-if-true _ _ d)  = no-err d
    no-err (e-if-false _ _ d) = no-err d
    no-err (e-if-stop d)      = no-err d
    no-err (e-let-val _ d)    = no-err d
    no-err (e-let-stop d)     = no-err d
    no-err (e-call _ d)       = no-err d
    no-err (e-call-stop d)    = no-err* d
    no-err* (a-stop₁ d)       = no-err d
    no-err* (a-stop₂ _ d)     = no-err* d

  ----------------------------------------------------------------------
  -- Spec semantics: what the obligations of one function say. A call is
  -- not run. It is replaced by its contract, after the checks that the call
  -- rule makes at the call site: the callee's `@pre` (VC-CALLPRE), and
  -- either a decreasing measure on a call to the same function (VC-TERM) or
  -- a lower rank. A failed check ends the run in `err`.

  module Spec (P : Program) (C : Contracts) where
    open Program P
    open Contracts C
    open Concrete P

    Decr : ∀ f → Vec V (arity f) → ∀ g → Vec V (arity g) → g ≡ f → Set
    Decr f ps .f vs refl = (+ 0 ≤ℤ measure f ps) × (measure f vs <ℤ measure f ps)

    Allowed : ∀ f → Vec V (arity f) → ∀ g → Vec V (arity g) → Set
    Allowed f ps g vs = Σ (g ≡ f) (Decr f ps g vs) ⊎ (g ≢ f × rank g <ℕ rank f)

    -- `Sem f ps ρ e o`: in the body of `f`, called with `ps`, the
    -- expression `e` in the environment `ρ` can end in `o`.
    data Sem  (f : FName) (ps : Vec V (arity f)) :
              ∀ {n} → Vec V n → Expr n → Outcome V → Set
    data Sem* (f : FName) (ps : Vec V (arity f)) :
              ∀ {n k} → Vec V n → Vec (Expr n) k → Outcome (Vec V k) → Set

    data Sem f ps where
      s-var        : ∀ {n} {ρ : Vec V n} i → Sem f ps ρ (var i) (val (lookup ρ i))
      s-lit        : ∀ {n} {ρ : Vec V n} v → Sem f ps ρ (lit v) (val v)
      s-prim       : ∀ {n k} {ρ : Vec V n} {p : Prim k} {es vs v} →
                     Sem* f ps ρ es (val vs) → apply p vs ≡ just v → Sem f ps ρ (prim p es) (val v)
      s-prim-raise : ∀ {n k} {ρ : Vec V n} {p : Prim k} {es vs} →
                     Sem* f ps ρ es (val vs) → apply p vs ≡ nothing → Sem f ps ρ (prim p es) (stop raise)
      s-prim-stop  : ∀ {n k} {ρ : Vec V n} {p : Prim k} {es s} →
                     Sem* f ps ρ es (stop s) → Sem f ps ρ (prim p es) (stop s)
      s-if-true    : ∀ {n} {ρ : Vec V n} {c a b v o} →
                     Sem f ps ρ c (val v) → truthy v ≡ true → Sem f ps ρ a o → Sem f ps ρ (if′ c a b) o
      s-if-false   : ∀ {n} {ρ : Vec V n} {c a b v o} →
                     Sem f ps ρ c (val v) → truthy v ≡ false → Sem f ps ρ b o → Sem f ps ρ (if′ c a b) o
      s-if-stop    : ∀ {n} {ρ : Vec V n} {c a b s} →
                     Sem f ps ρ c (stop s) → Sem f ps ρ (if′ c a b) (stop s)
      s-let-val    : ∀ {n} {ρ : Vec V n} {e b v o} →
                     Sem f ps ρ e (val v) → Sem f ps (v ∷ ρ) b o → Sem f ps ρ (let′ e b) o
      s-let-stop   : ∀ {n} {ρ : Vec V n} {e b s} →
                     Sem f ps ρ e (stop s) → Sem f ps ρ (let′ e b) (stop s)
      s-call-stop  : ∀ {n} {ρ : Vec V n} {g es s} →
                     Sem* f ps ρ es (stop s) → Sem f ps ρ (call g es) (stop s)
      s-call-pre   : ∀ {n} {ρ : Vec V n} {g es vs} →
                     Sem* f ps ρ es (val vs) → ¬ Pre g vs → Sem f ps ρ (call g es) (stop err)
      s-call-bad   : ∀ {n} {ρ : Vec V n} {g es vs} →
                     Sem* f ps ρ es (val vs) → ¬ Allowed f ps g vs → Sem f ps ρ (call g es) (stop err)
      s-call-val   : ∀ {n} {ρ : Vec V n} {g es vs v} →
                     Sem* f ps ρ es (val vs) → Pre g vs → Allowed f ps g vs → Post g vs v →
                     Sem f ps ρ (call g es) (val v)
      s-call-raise : ∀ {n} {ρ : Vec V n} {g es vs} →
                     Sem* f ps ρ es (val vs) → Pre g vs → Allowed f ps g vs →
                     Sem f ps ρ (call g es) (stop raise)

    data Sem* f ps where
      s-nil   : ∀ {n} {ρ : Vec V n} → Sem* f ps ρ [] (val [])
      s-cons  : ∀ {n k} {ρ : Vec V n} {e v} {es : Vec (Expr n) k} {vs} →
                Sem f ps ρ e (val v) → Sem* f ps ρ es (val vs) → Sem* f ps ρ (e ∷ es) (val (v ∷ vs))
      s-stop₁ : ∀ {n k} {ρ : Vec V n} {e s} {es : Vec (Expr n) k} →
                Sem f ps ρ e (stop s) → Sem* f ps ρ (e ∷ es) (stop s)
      s-stop₂ : ∀ {n k} {ρ : Vec V n} {e v s} {es : Vec (Expr n) k} →
                Sem f ps ρ e (val v) → Sem* f ps ρ es (stop s) → Sem* f ps ρ (e ∷ es) (stop s)

    -- The obligations of `f`, read semantically: under `@pre`, no spec run
    -- of the body ends in `err`, and each value it returns satisfies `@post`.
    -- The VC bridge (the brief, obligation B1) is to show that unsat
    -- VC-CALLPRE, VC-TERM and VC-POST scripts give this.
    SpecValid : FName → Set
    SpecValid f = ∀ (ps : Vec V (arity f)) → Pre f ps →
                  ∀ o → Sem f ps ps (body f) o →
                  (o ≢ stop err) × (∀ v → o ≡ val v → Post f ps v)

    -- WP-28: if the obligations of every function hold, every call with its
    -- `@pre` true terminates, and if it returns, the value satisfies `@post`.
    -- A run may still raise. That is total correctness up to BEAM exceptions.
    Composition : Set
    Composition = (∀ f → SpecValid f) →
                  ∀ f (ps : Vec V (arity f)) → Pre f ps →
                  ∃[ o ] (ps ⊢ body f ⇓ o) × (∀ v → o ≡ val v → Post f ps v)

    -- The induction hypothesis at a caller `f` with `ps`: each allowed call
    -- with its `@pre` true has a run that respects `@post`.
    IH : ∀ f → Vec V (arity f) → Set
    IH f ps = ∀ g (vs : Vec V (arity g)) → Allowed f ps g vs → Pre g vs →
              ∃[ o ] (vs ⊢ body g ⇓ o) × (∀ v → o ≡ val v → Post g vs v)

    -- The step lemma: under the hypothesis, an expression with no spec run
    -- that ends in `err` has a concrete run, which is also one of its spec
    -- runs. With it, `Composition` follows by well-founded induction on the
    -- pair (rank f, μ), where μ is 0 for a negative measure and suc |m|
    -- otherwise: a decreasing call from a non-negative measure lowers μ.
    Simulation : Set
    Simulation = ∀ f (ps : Vec V (arity f)) → IH f ps →
                 ∀ {n} (ρ : Vec V n) (e : Expr n) →
                 (∀ o → Sem f ps ρ e o → o ≢ stop err) →
                 ∃[ o ] (ρ ⊢ e ⇓ o) × Sem f ps ρ e o
