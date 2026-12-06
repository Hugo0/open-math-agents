import Mathlib

/-!
# The norm of a polynomial in a skew polynomial ring lies in the center

Source: https://mathoverflow.net/questions/140892

Let `K` be a field, `σ : K ≃+* K` a field automorphism of finite order `m ≥ 1` (`σ^[m] = id`),
and `F = {a : K | σ a = a}` the invariant subfield of `σ`. Consider the skew polynomial ring
`K[x; σ]` with commutation relation `x * a = σ a * x`.

Since `x^m` commutes with all elements of `K` and with `x`, `K[x; σ]` is a free left module of
rank `m` over the commutative polynomial ring `K[x^m]` with basis `1, x, ..., x^(m-1)`.
For any `f ∈ K[x; σ]`, right multiplication `g ↦ g * f` is a left `K[x^m]`-linear endomorphism
of `K[x; σ]`. Its norm `n(f) ∈ K[x^m]` is the determinant of its matrix representation in this
basis.

We state that for every `f ∈ K[x; σ]`:
1. Every coefficient of `n(f) ∈ K[x^m]` is fixed by `σ` (so `n(f) ∈ F[x^m] ⊆ F(x^m)`).
2. The embedded element `n(f)` lies in the center of `K[x; σ]`.
-/

namespace OMA.S_mo_140892

/-- The skew polynomial ring `K[x; σ]` represented by its underlying coefficient polynomial,
with multiplication twisted by `x * a = σ a * x`. -/
structure SkewPoly (K : Type*) [Field K] (σ : K ≃+* K) where
  toPoly : Polynomial K

namespace SkewPoly

variable {K : Type*} [Field K] {σ : K ≃+* K}

/-- The `k`-th coefficient of a skew polynomial. -/
def coeff (f : SkewPoly K σ) (k : ℕ) : K := f.toPoly.coeff k

/-- Monomial `a * x^n` in `K[x; σ]`. -/
noncomputable def monomial (n : ℕ) (a : K) : SkewPoly K σ :=
  ⟨Polynomial.monomial n a⟩

/-- Constant skew polynomial `a`. -/
noncomputable def C (a : K) : SkewPoly K σ := ⟨Polynomial.C a⟩

/-- The indeterminate `x` in `K[x; σ]`. -/
noncomputable def X : SkewPoly K σ := ⟨Polynomial.X⟩

noncomputable instance : Zero (SkewPoly K σ) := ⟨⟨0⟩⟩
noncomputable instance : One (SkewPoly K σ) := ⟨⟨1⟩⟩
noncomputable instance : Add (SkewPoly K σ) := ⟨fun f g => ⟨f.toPoly + g.toPoly⟩⟩
noncomputable instance : Neg (SkewPoly K σ) := ⟨fun f => ⟨-f.toPoly⟩⟩
noncomputable instance : Sub (SkewPoly K σ) := ⟨fun f g => ⟨f.toPoly - g.toPoly⟩⟩

/-- Skew multiplication on `K[x; σ]`: `(∑ f_i x^i) * (∑ g_j x^j) = ∑ f_i σ^i(g_j) x^(i+j)`. -/
noncomputable def mul (f g : SkewPoly K σ) : SkewPoly K σ :=
  ⟨∑ i ∈ f.toPoly.support, ∑ j ∈ g.toPoly.support,
    Polynomial.monomial (i + j) (f.toPoly.coeff i * (σ^[i]) (g.toPoly.coeff j))⟩

noncomputable instance : Mul (SkewPoly K σ) := ⟨mul⟩

/-- Embed a polynomial `p(T) ∈ K[T]` as `p(x^m) ∈ K[x; σ]`. -/
noncomputable def embed (m : ℕ) (p : Polynomial K) : SkewPoly K σ :=
  ⟨∑ q ∈ p.support, Polynomial.monomial (q * m) (p.coeff q)⟩

/-- The `j`-th `K[x^m]`-coordinate of `g ∈ K[x; σ]` in the basis `1, x, ..., x^(m-1)`:
the coefficient of `T^q` is the `(q * m + j)`-th coefficient of `g`. -/
noncomputable def coord (m : ℕ) (j : Fin m) (g : SkewPoly K σ) : Polynomial K :=
  ∑ q ∈ Finset.range (g.toPoly.natDegree + 1),
    Polynomial.monomial q (g.toPoly.coeff (q * m + j.1))

/-- Matrix representation of right multiplication `g ↦ g * f` on the free left `K[x^m]`-module
`K[x; σ]` with basis `1, x, ..., x^(m-1)`. Entry `(j, i)` is the `j`-th `K[x^m]`-coordinate
of `x^i * f`. -/
noncomputable def rightMulMatrix (m : ℕ) (f : SkewPoly K σ) :
    Matrix (Fin m) (Fin m) (Polynomial K) :=
  fun j i => coord m j (monomial i.1 (1 : K) * f)

/-- The norm `n(f) ∈ K[x^m]` of `f ∈ K[x; σ]`, defined as the determinant of the matrix
representation of right multiplication by `f` on the left `K[x^m]`-module `K[x; σ]`. -/
noncomputable def norm (m : ℕ) (f : SkewPoly K σ) : Polynomial K :=
  (rightMulMatrix m f).det

end SkewPoly

/-- **MathOverflow 140892**: For a field `K`, an automorphism `σ : K ≃+* K` with `σ^[m] = id`
(`m > 0`), and any skew polynomial `f ∈ K[x; σ]`, the norm `n(f) ∈ K[x^m]` has all its
coefficients in the fixed subfield `F = K^σ` (hence `n(f) ∈ F[x^m] ⊆ F(x^m)`), and its image
`embed m (n(f))` lies in the center of `K[x; σ]`. -/
theorem main :
    ∀ (K : Type*) [Field K] (σ : K ≃+* K) (m : ℕ), 0 < m →
      (∀ a : K, (σ^[m]) a = a) →
      ∀ f : SkewPoly K σ,
        (∀ k : ℕ, σ ((SkewPoly.norm m f).coeff k) = (SkewPoly.norm m f).coeff k) ∧
        (∀ g : SkewPoly K σ,
          SkewPoly.embed m (SkewPoly.norm m f) * g =
            g * SkewPoly.embed m (SkewPoly.norm m f)) := by
  sorry

end OMA.S_mo_140892
