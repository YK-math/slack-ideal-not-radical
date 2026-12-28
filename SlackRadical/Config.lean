module

public import Mathlib
public import SlackRadical.Core

@[expose] public section

namespace SlackRadical

section Det

variable {R : Type*} [CommRing R]

/-- The determinant of three vectors. -/
def det3 (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The coordinates of the cross product of two vectors. -/
def cr (e : Fin 3) (a b : Fin 3 → R) : R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] e

/-- The derivative of the determinant. -/
def ddet (a a' b b' c c' : Fin 3 → R) : R := det3 a' b c + det3 a b' c + det3 a b c'

end Det

/-- The 18 vectors, in the order `1, 3, 6, -2, -6, 4, -4, -5, 5, -7, 7, 8, -8, -9, 10, -10, -11, -12`
of the signed directions; `⟨a, b⟩` is `a + b √2`. -/
def g0 : Fin 18 → Fin 3 → ℤ√2 := ![
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![-1, -1, 0],
    ![0, 0, -1],
    ![1, 1, 1],
    ![-1, -1, -1],
    ![0, -1, -1],
    ![0, 1, 1],
    ![-1, ⟨0, -1⟩, -1],
    ![1, ⟨0, 1⟩, 1],
    ![1, ⟨1, 1⟩, ⟨0, 1⟩],
    ![-1, ⟨-1, -1⟩, ⟨0, -1⟩],
    ![-1, 0, ⟨-2, 1⟩],
    ![1, 2, ⟨0, 1⟩],
    ![-1, -2, ⟨0, -1⟩],
    ![-1, ⟨-1, -1⟩, -2],
    ![-1, -2, ⟨-4, 2⟩]]

/-- The first order deformation of the 18 vectors. -/
def g1 : Fin 18 → Fin 3 → ℤ√2 := ![
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, -1, 0],
    ![0, 1, 0],
    ![0, ⟨1, -2⟩, ⟨1, -2⟩],
    ![0, ⟨-1, 2⟩, ⟨-1, 2⟩],
    ![0, 0, ⟨-7, 4⟩],
    ![0, ⟨-4, 2⟩, ⟨1, -2⟩],
    ![0, ⟨4, -2⟩, ⟨-1, 2⟩],
    ![0, ⟨-1, 2⟩, ⟨0, 2⟩],
    ![0, ⟨4, -2⟩, ⟨-10, 8⟩]]

/-- The `i`-th row is a linear relation between the 18 vectors, with coefficient zero at the `i`-th
vector and positive coefficients at the others. -/
def rel0 : Fin 18 → Fin 18 → ℤ√2 := ![
    ![0, ⟨0, 1⟩, 1, 1, ⟨-5, 4⟩, ⟨6, -2⟩, ⟨2, -1⟩, 1, ⟨3, -2⟩, ⟨3, -2⟩, 1, ⟨3, -2⟩, ⟨-1, 1⟩, 1, 1, ⟨3, -2⟩, 1, 1],
    ![1, 0, 1, 1, 1, ⟨11, -7⟩, ⟨4, -2⟩, ⟨0, 1⟩, 1, ⟨-1, 1⟩, ⟨3, -2⟩, ⟨-3, 3⟩, ⟨3, -2⟩, ⟨-1, 1⟩, ⟨3, -2⟩, ⟨3, -2⟩, ⟨3, -2⟩, ⟨3, -2⟩],
    ![1, 1, 0, 1, ⟨-1, 1⟩, 1, ⟨-7, 5⟩, 1, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨3, -2⟩, ⟨-7, 5⟩, 1, ⟨-1, 1⟩, 2, 1, ⟨3, -2⟩, ⟨3, -2⟩],
    ![1, 1, ⟨-1, 2⟩, 0, 1, ⟨4, -2⟩, 1, ⟨-7, 5⟩, ⟨0, 1⟩, ⟨3, -2⟩, ⟨3, -2⟩, ⟨2, -1⟩, 1, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨3, -2⟩, 2, ⟨2, -1⟩],
    ![1, 2, ⟨4, -2⟩, ⟨-1, 1⟩, 0, ⟨1, 2⟩, 1, ⟨3, -2⟩, ⟨3, -2⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨3, -2⟩, ⟨3, -2⟩, ⟨0, 1⟩, ⟨2, -1⟩, ⟨2, -1⟩, 1, 1],
    ![1, 1, 1, 1, ⟨-1, 1⟩, 0, 1, 1, ⟨3, -2⟩, 1, ⟨0, 2⟩, ⟨-1, 1⟩, 1, ⟨2, -1⟩, 2, 1, ⟨-7, 5⟩, ⟨2, -1⟩],
    ![1, ⟨0, 1⟩, 1, 1, 1, 1, 0, ⟨10, -7⟩, ⟨0, 1⟩, 1, ⟨0, 2⟩, ⟨-4, 3⟩, 1, ⟨2, -1⟩, ⟨4, -2⟩, 1, ⟨-3, 3⟩, ⟨-1, 1⟩],
    ![1, 1, 1, 1, ⟨-7, 6⟩, ⟨4, -2⟩, 1, 0, ⟨0, 1⟩, ⟨3, -2⟩, ⟨0, 2⟩, ⟨3, -2⟩, 1, ⟨2, -1⟩, 2, ⟨3, -2⟩, ⟨-3, 3⟩, 2],
    ![1, 1, 1, 1, ⟨-1, 1⟩, 1, 1, 1, 0, ⟨-1, 1⟩, ⟨10, -7⟩, ⟨-13, 10⟩, 1, ⟨-1, 1⟩, 1, ⟨-7, 5⟩, ⟨3, -2⟩, ⟨3, -2⟩],
    ![1, 1, 1, 1, 1, 1, 1, ⟨10, -7⟩, ⟨0, 1⟩, 0, ⟨0, 2⟩, ⟨-4, 3⟩, 1, ⟨2, -1⟩, ⟨4, -2⟩, 1, ⟨-3, 3⟩, ⟨-1, 1⟩],
    ![1, 1, ⟨0, 1⟩, ⟨3, -2⟩, 1, ⟨1, 1⟩, 1, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨-1, 1⟩, 0, 1, 1, ⟨5, -3⟩, ⟨2, -1⟩, 1, ⟨-4, 3⟩, ⟨-1, 1⟩],
    ![1, 1, 2, ⟨3, -2⟩, ⟨-1, 2⟩, 2, 1, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨1, 1⟩, 0, 1, 1, ⟨3, -1⟩, 1, ⟨0, 1⟩, 1],
    ![1, 1, 1, 1, ⟨-1, 1⟩, 1, 1, 1, ⟨-1, 1⟩, 1, ⟨11, -7⟩, ⟨-14, 10⟩, 0, ⟨-1, 1⟩, 1, ⟨-7, 5⟩, ⟨2, -1⟩, ⟨3, -2⟩],
    ![1, 1, 1, ⟨3, -2⟩, 1, 1, 1, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-4, 3⟩, ⟨-1, 1⟩, 1, 0, ⟨3, -1⟩, 1, ⟨-7, 5⟩, ⟨2, -1⟩],
    ![1, 1, ⟨3, -1⟩, 1, 1, ⟨11, -7⟩, 1, 1, ⟨0, 1⟩, 1, ⟨0, 2⟩, ⟨-3, 3⟩, 1, ⟨2, -1⟩, 0, ⟨3, -2⟩, ⟨-3, 3⟩, ⟨3, -2⟩],
    ![1, 1, 2, ⟨3, -2⟩, 1, 1, 1, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-3, 3⟩, ⟨-1, 1⟩, 1, 1, ⟨2, -1⟩, 0, ⟨-7, 5⟩, ⟨2, -1⟩],
    ![1, 1, 2, ⟨3, -2⟩, 1, 1, 1, ⟨-1, 2⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨11, -7⟩, ⟨-14, 10⟩, 1, 1, ⟨2, -1⟩, ⟨-7, 5⟩, 0, ⟨3, -2⟩],
    ![1, 1, ⟨1, 1⟩, ⟨3, -2⟩, 1, 1, 1, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨1, 1⟩, 1, 1, 1, ⟨2, -1⟩, 1, ⟨0, 1⟩, 0]]

/-- Positivity of `a + b √2`, decided with integers. -/
def pos (u : ℤ√2) : Bool :=
  (decide (0 < u.re) && decide (2 * u.im ^ 2 < u.re ^ 2)) ||
    (decide (0 < u.im) && decide (u.re ^ 2 < 2 * u.im ^ 2))

/-- All given numbers are positive, or all are negative. -/
def same3 (p q r : ℤ√2) : Bool := (pos p && pos q && pos r) || (pos (-p) && pos (-q) && pos (-r))

def test2 (i j : Fin 18) : Bool := decide (g0 i = -g0 j)

def test3 (i j k : Fin 18) : Bool :=
  decide (det3 (g0 i) (g0 j) (g0 k) = 0) &&
    decide (∃ e, same3 (cr e (g0 j) (g0 k)) (cr e (g0 k) (g0 i)) (cr e (g0 i) (g0 j)) = true)

def test4 (i j k l : Fin 18) : Bool :=
  same3 (det3 (g0 j) (g0 k) (g0 l)) (-det3 (g0 i) (g0 k) (g0 l)) (det3 (g0 i) (g0 j) (g0 l)) &&
    same3 (-det3 (g0 i) (g0 k) (g0 l)) (det3 (g0 i) (g0 j) (g0 l)) (-det3 (g0 i) (g0 j) (g0 k))

theorem rel0_ker : ∀ i r, ∑ j, rel0 i j * g0 j r = 0 := by decide +kernel

theorem rel0_self : ∀ i, rel0 i i = 0 := by decide +kernel

theorem rel0_pos : ∀ i j, i ≠ j → pos (rel0 i j) = true := by decide +kernel

theorem g0_ne : ∀ i, g0 i ≠ 0 := by decide +kernel

theorem cr_zero : ∀ i j, i ≠ j → (∀ e, cr e (g0 i) (g0 j) = 0) → g0 i = -g0 j := by decide +kernel

theorem g1_neg : ∀ i j, g0 i = -g0 j → g1 i = -g1 j := by decide +kernel

theorem ddet_zero : ∀ i j k, det3 (g0 i) (g0 j) (g0 k) = 0 →
    ddet (g0 i) (g1 i) (g0 j) (g1 j) (g0 k) (g1 k) = 0 := by decide +kernel

theorem count2 : (∑ i, ∑ j, if i < j ∧ test2 i j = true then 1 else 0) = 6 := by decide +kernel

theorem count3 : (∑ i, ∑ j, ∑ k, if (i < j ∧ j < k) ∧ test3 i j k = true then 1 else 0) = 16 := by
  decide +kernel

theorem count4 : (∑ i, ∑ j, ∑ k, ∑ l, if (i < j ∧ j < k ∧ k < l) ∧ test4 i j k l = true
    then 1 else 0) = 206 := by
  decide +kernel

end SlackRadical
