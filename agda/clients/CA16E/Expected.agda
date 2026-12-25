{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E, the expectation: source terms WRITTEN BY HAND, for parameters in two orders.
-- CA13F.Spec has the six forms with the parameters t, b, c. Here are the same six with
-- c, t, b, and four further forms with both orders. Nothing here is the result of a renaming
-- or of a reader of declarations; besides the source language only CA13F's handwritten
-- terms are imported, for the functions that are called.
--
-- The change of order is a rotation and not an exchange of two. An exchange is its own
-- inverse, so a renaming in the wrong direction would pass.
module CA16E.Expected where

open import Kics.Base
open import Meaning.Demand
open import CA13F.Spec using (Three; counted; _+ᵉ_)

-- A function that doesn't read its first argument
latter : Exp (∅ ▸ nat ▸ nat) nat
latter = var here

latterᵉ : ∀ {Γ} → Exp Γ nat → Exp Γ nat → Exp Γ nat
latterᵉ a b = call latter (ε ▹ a ▹ b)

-- The origins in the order c, t, b, with b newest: at the outside, under one binder, under
-- two and under three
module Turned where
  module Out where
    b t c : Exp Three nat
    b = var here
    t = var (there here)
    c = var (there (there here))
  module In₁ where
    x b t c : Exp (Three ▸ nat) nat
    x = var here
    b = var (there here)
    t = var (there (there here))
    c = var (there (there (there here)))
  module In₂ where
    y x b t c : Exp (Three ▸ nat ▸ nat) nat
    y = var here
    x = var (there here)
    b = var (there (there here))
    t = var (there (there (there here)))
    c = var (there (there (there (there here))))
  module In₃ where
    z y x b t c : Exp (Three ▸ nat ▸ nat ▸ nat) nat
    z = var here
    y = var (there here)
    x = var (there (there here))
    b = var (there (there (there here)))
    t = var (there (there (there (there here))))
    c = var (there (there (there (there (there here)))))

  ignoring asking unread drawn renamed inside deep oneDraw twoDraws passed : Exp Three (nat ⊗ nat)
  ignoring = bindᵉ {σ = nat} failᵉ (bindᵉ (counted In₁.c) (pairᵉ In₂.y In₂.t))
  asking   = bindᵉ {σ = nat} failᵉ (bindᵉ (counted In₁.c) (pairᵉ In₂.y In₂.x))
  unread   = bindᵉ (counted Out.b) (bindᵉ (sucᵉ (sucᵉ zeroᵉ)) (pairᵉ In₂.y In₂.t))
  drawn    = bindᵉ (counted Out.b) (bindᵉ (counted In₁.c) (pairᵉ In₂.x In₂.y))
  renamed  = bindᵉ Out.t (bindᵉ In₁.c (pairᵉ In₂.y In₂.x))
  inside   = bindᵉ (bindᵉ (counted Out.b) (In₁.x +ᵉ In₁.x)) (bindᵉ (counted In₁.c) (pairᵉ In₂.y (In₂.x +ᵉ In₂.t)))
  -- Three binders; each bound term and the body read a parameter.
  deep     = bindᵉ Out.t (bindᵉ (counted In₁.b) (bindᵉ (In₂.x +ᵉ In₂.c) (pairᵉ (In₃.z +ᵉ In₃.b) (In₃.y +ᵉ In₃.x))))
  -- One draw read twice, and two draws, both beneath a binder
  oneDraw     = bindᵉ Out.t (bindᵉ (counted In₁.b) (pairᵉ (In₂.y +ᵉ In₂.x) (In₂.y +ᵉ In₂.c)))
  twoDraws    = bindᵉ Out.t (pairᵉ (counted In₁.b +ᵉ In₁.x) (counted In₁.b +ᵉ In₁.c))
  -- A failure as an argument that the called function doesn't read
  passed   = bindᵉ (counted Out.c) (pairᵉ (latterᵉ failᵉ In₁.t) (In₁.x +ᵉ In₁.b))

-- The four further forms in the order t, b, c, with c newest
module Straight where
  module Out where
    c b t : Exp Three nat
    c = var here
    b = var (there here)
    t = var (there (there here))
  module In₁ where
    x c b t : Exp (Three ▸ nat) nat
    x = var here
    c = var (there here)
    b = var (there (there here))
    t = var (there (there (there here)))
  module In₂ where
    y x c b t : Exp (Three ▸ nat ▸ nat) nat
    y = var here
    x = var (there here)
    c = var (there (there here))
    b = var (there (there (there here)))
    t = var (there (there (there (there here))))
  module In₃ where
    z y x c b t : Exp (Three ▸ nat ▸ nat ▸ nat) nat
    z = var here
    y = var (there here)
    x = var (there (there here))
    c = var (there (there (there here)))
    b = var (there (there (there (there here))))
    t = var (there (there (there (there (there here)))))

  deep oneDraw twoDraws passed : Exp Three (nat ⊗ nat)
  deep   = bindᵉ Out.t (bindᵉ (counted In₁.b) (bindᵉ (In₂.x +ᵉ In₂.c) (pairᵉ (In₃.z +ᵉ In₃.b) (In₃.y +ᵉ In₃.x))))
  oneDraw   = bindᵉ Out.t (bindᵉ (counted In₁.b) (pairᵉ (In₂.y +ᵉ In₂.x) (In₂.y +ᵉ In₂.c)))
  twoDraws  = bindᵉ Out.t (pairᵉ (counted In₁.b +ᵉ In₁.x) (counted In₁.b +ᵉ In₁.c))
  passed = bindᵉ (counted Out.c) (pairᵉ (latterᵉ failᵉ In₁.t) (In₁.x +ᵉ In₁.b))
