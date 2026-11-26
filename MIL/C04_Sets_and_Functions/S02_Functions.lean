import MIL.Common
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

variable {α β : Type*}
variable (f : α → β)
variable (s t : Set α)
variable (u v : Set β)

open Function
open Set

example : f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v := by -- f ⁻¹' is preimage
  ext
  rfl

example : f '' (s ∪ t) = f '' s ∪ f '' t := by --f '' is the image
  ext y; constructor
  · rintro ⟨x, xs | xt, rfl⟩
    · left
      use x, xs
    right
    use x, xt
  rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
  · use x, Or.inl xs
  use x, Or.inr xt

example : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  show f x ∈ f '' s
  use x, xs

example : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v := by
  constructor
  · intro h y ys
    simp at h
    exact h ys
  intro h y yfs
  simp at yfs
  rcases yfs with ⟨z, zs, fzy⟩
  rw [subset_def] at h
  have g : z ∈ f ⁻¹' v := h z zs
  simp at g
  rwa [fzy] at g


example (h : Injective f) : f ⁻¹' (f '' s) ⊆ s := by
  rintro gfs ⟨y,ys,fyg⟩
  apply h at fyg
  rwa [fyg] at ys


example : f '' (f ⁻¹' u) ⊆ u := by
  intro g k
  simp at k
  rcases k with ⟨x, fxu, fxg⟩
  rwa [fxg] at fxu

example (h : Surjective f) : u ⊆ f '' (f ⁻¹' u) := by
  sorry

example (h : s ⊆ t) : f '' s ⊆ f '' t := by
  intro x g
  simp at g;simp
  rcases g with ⟨x₁,x₁s,fx₁⟩
  use x₁
  constructor
  · rw [subset_def] at h
    exact h x₁ x₁s
  exact fx₁

example (h : u ⊆ v) : f ⁻¹' u ⊆ f ⁻¹' v := by
  sorry

example : f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  sorry

example : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  intro x g
  simp at g
  rcases g with ⟨x₁,⟨x₁s,x₁t⟩,fx₁⟩
  simp
  constructor
  · use x₁
  use x₁

example (h : Injective f) : f '' s ∩ f '' t ⊆ f '' (s ∩ t) := by
  sorry

example : f '' s \ f '' t ⊆ f '' (s \ t) := by
  sorry

example : f ⁻¹' u \ f ⁻¹' v ⊆ f ⁻¹' (u \ v) := by
  intro x g
  simpa using g


example : f '' s ∩ v = f '' (s ∩ f ⁻¹' v) := by
  sorry

example : f '' (s ∩ f ⁻¹' u) ⊆ f '' s ∩ u := by
  sorry

example : s ∩ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∩ u) := by
  intro x g
  simp; simp at g
  constructor
  · use x
    constructor
    · exact g.1
    rfl
  exact g.2


example : s ∪ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∪ u) := by
  sorry

variable {I : Type*} (A : I → Set α) (B : I → Set β)

example : (f '' ⋃ i, A i) = ⋃ i, f '' A i := by
  ext x
  simp
  constructor
  · intro z
    rcases z with ⟨ x₁, ⟨i,x₁A⟩,fx₁⟩
    use i
    use x₁
  intro z
  rcases z with ⟨i, x₁,x₁A,fx₁⟩
  use x₁
  constructor
  · use i
  exact fx₁

example : (f '' ⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  sorry

example (i : I) (injf : Injective f) : (⋂ i, f '' A i) ⊆ f '' ⋂ i, A i := by
  intro x h
  simp; simp at h
  rcases h i with ⟨ x1,⟨x1A,fx1⟩⟩
  use x1
  constructor
  · intro j
    rcases h j with ⟨ x2,⟨x2A,fx2⟩⟩
    rw [← fx2] at fx1
    have x1eqx2 : x1=x2 := injf fx1
    rw [x1eqx2]
    exact x2A
  exact fx1


example : (f ⁻¹' ⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  sorry

example : (f ⁻¹' ⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  ext x
  simp

example : InjOn f s ↔ ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂ :=
  Iff.refl _

end

section

open Set Real

example : InjOn log { x | x > 0 } := by
  intro x xpos y ypos e
  calc
    x = exp (log x) := by rw [exp_log xpos]
    _ = exp (log y) := by rw [e]
    _ = y := by rw [exp_log ypos]


example : range exp = { y | y > 0 } := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    apply exp_pos
  intro ypos
  use log y
  rw [exp_log ypos]

example : InjOn sqrt { x | x ≥ 0 } := by
  intro x xpos y ypos e
  have xx : √y * √y = √x * √x := by rw [e]
  rw [mul_self_sqrt xpos, mul_self_sqrt ypos] at xx
  exact xx.symm



example : InjOn (fun x ↦ x ^ 2) { x : ℝ | x ≥ 0 } := by
  intro x xpos y ypos e
  simp at e
  apply congrArg sqrt at e
  rwa [Real.sqrt_sq xpos, Real.sqrt_sq ypos] at e


example : sqrt '' { x | x ≥ 0 } = { y | y ≥ 0 } := by
  ext x
  constructor
  · intro k
    simp at k
    rcases k with ⟨x1,x1pos,sqrx1⟩
    rw [← sqrx1]
    apply sqrt_nonneg x1
  intro k
  simp
  use x^2
  constructor
  · exact sq_nonneg x
  apply sqrt_sq k


example : (range fun x ↦ x ^ 2) = { y : ℝ | y ≥ 0 } := by
  ext x
  simp
  constructor
  · intro k
    rcases k with ⟨y, y2x⟩
    rw [← y2x]
    exact sq_nonneg y
  intro k
  use √x
  apply sq_sqrt k

end

section
variable {α β : Type*} [Inhabited α]

#check (default : α)

variable (P : α → Prop) (h : ∃ x, P x)

#check Classical.choose h

example : P (Classical.choose h) :=
  Classical.choose_spec h

noncomputable section

open Classical

def inverse (f : α → β) : β → α := fun y : β ↦
  if h : ∃ x, f x = y then Classical.choose h else default

theorem inverse_spec {f : α → β} (y : β) (h : ∃ x, f x = y) : f (inverse f y) = y := by
  rw [inverse, dif_pos h]
  exact Classical.choose_spec h

variable (f : α → β)

open Function

example : Injective f ↔ LeftInverse (inverse f) f := by
  constructor
  · intro injf
    rw [Injective] at injf
    rw [LeftInverse]
    intro x
    have g : ∃ x_1, f x_1 = f x := by
      use x
    have j : f (inverse f (f x)) = f x := inverse_spec (f x) g
    exact injf j
  intro lif

  rw [Injective]
  intro a₁ a₂ fa12
  have gfa12 : inverse f (f a₁) = inverse f (f a₂) := (congrArg (inverse f) fa12)
  rwa [ lif a₁, lif a₂] at gfa12


example : Surjective f ↔ RightInverse (inverse f) f :=
  sorry

end

section
variable {α : Type*}
open Function

theorem Cantor : ∀ f : α → Set α, ¬Surjective f := by
  intro f surjf
  let S := { i | i ∉ f i }
  rcases surjf S with ⟨j, h⟩
  have h₁ : j ∉ f j := by
    intro h'
    have : j ∉ f j := by rwa [h] at h'
    contradiction
  have h₂ : j ∈ S
  sorry
  have h₃ : j ∉ S
  sorry
  contradiction

-- COMMENTS: TODO: improve this
end
