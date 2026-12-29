/-
https://github.com/makai891124-prog/das-mobius-forcing-confinement/blob/f4c521d729116766c60d1c4bafe41a51141a6493/lean/MobiusFrameAndForcing.lean
Extracted lines 23-56, 130-245, 276-312. Namespace and module wrapper only.

MIT License

Copyright (c) 2026 makai891124-prog

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace DASMobius

/-- Primitive binary distinction represented as the multiplicative group Z_2 = {+1, -1}. -/
inductive Sign : Type where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

def Sign.mul : Sign → Sign → Sign
  | .pos, s    => s
  | s,    .pos => s
  | .neg, .neg => .pos

def Sign.toInt : Sign → Int
  | .pos => 1
  | .neg => -1

instance : Mul Sign := ⟨Sign.mul⟩

theorem sign_mul_assoc (a b c : Sign) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sign_mul_comm (a b : Sign) : a * b = b * a := by
  cases a <;> cases b <;> rfl

theorem sign_mul_self (a : Sign) : a * a = .pos := by
  cases a <;> rfl

theorem sign_pos_mul (a : Sign) : .pos * a = a := by
  cases a <;> rfl

theorem sign_mul_pos (a : Sign) : a * .pos = a := by
  cases a <;> rfl

theorem sign_mul_toInt (a b : Sign) : (a * b).toInt = a.toInt * b.toInt := by
  cases a <;> cases b <;> rfl

/-- A discrete Z_2-bundle over an N-chart projective circle cover:
    g i in Z_2 is the transition sign gluing chart i to chart (i+1) mod N. -/
abbrev Z2Bundle (N : Nat) := Fin N → Sign

/-- Product of the first k entries of a sign function f : Nat -> Sign. -/
def signProd : Nat → (Nat → Sign) → Sign
  | 0,     _ => .pos
  | k + 1, f => signProd k f * f k

theorem signProd_mul (k : Nat) (f g : Nat → Sign) :
    signProd k (fun i => f i * g i) = signProd k f * signProd k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [signProd, ih]
    rw [sign_mul_assoc, ← sign_mul_assoc (signProd m g) (f m) (g m),
        sign_mul_comm (signProd m g) (f m), sign_mul_assoc (f m), ← sign_mul_assoc]

/-- Telescoping identity over Z_2: prod_{i < k} (lam(i) * lam(i+1)) = lam(0) * lam(k). -/
theorem signProd_telescope (k : Nat) (lam : Nat → Sign) :
    signProd k (fun i => lam i * lam (i + 1)) = lam 0 * lam k := by
  induction k with
  | zero => simp only [signProd, sign_mul_self]
  | succ m ih =>
    simp only [signProd, ih]
    rw [sign_mul_assoc, ← sign_mul_assoc (lam m) (lam m), sign_mul_self, sign_pos_mul]

/-- Global holonomy (First Stiefel-Whitney class w_1 in H^1(RP^1, Z_2)) of a Z_2 bundle. -/
def holonomy {N : Nat} (g : Z2Bundle N) : Sign :=
  signProd N (fun i => if h : i < N then g ⟨i, h⟩ else .pos)

/-- Local gauge transformation (chart frame sign re-orientation lam : Fin N -> Z_2). -/
def gaugeAct {N : Nat} (hN : N > 0) (lam : Fin N → Sign) (g : Z2Bundle N) : Z2Bundle N :=
  fun i => lam i * g i * lam ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩

theorem signProd_all_pos (k : Nat) : signProd k (fun _ => .pos) = .pos := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [signProd, ih, sign_mul_pos]

/-- Helper: cyclic index extension matches lam(i % N) for all i <= N. -/
theorem signProd_congr (k : Nat) (f1 f2 : Nat → Sign)
    (h : ∀ i, i < k → f1 i = f2 i) : signProd k f1 = signProd k f2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [signProd]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-- UNIVERSAL GAUGE INVARIANCE OF w_1:
    For EVERY N > 0, every Z_2-bundle g, and every local frame gauge transformation lam,
    the global holonomy w_1(gaugeAct lam g) = w_1(g)! -/
theorem w1_gauge_invariant {N : Nat} (hN : N > 0) (lam : Fin N → Sign) (g : Z2Bundle N) :
    holonomy (gaugeAct hN lam g) = holonomy g := by
  unfold holonomy
  let fG : Nat → Sign := fun i => if h : i < N then g ⟨i, h⟩ else .pos
  let fL : Nat → Sign := fun i => lam ⟨i % N, Nat.mod_lt _ hN⟩
  have heq : signProd N (fun i => if h : i < N then gaugeAct hN lam g ⟨i, h⟩ else .pos) =
             signProd N (fun i => (fL i * fL (i + 1)) * fG i) := by
    apply signProd_congr
    intro i hi
    have hfin : (⟨i % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    simp only [dite_eq_left hi, gaugeAct, fL, fG, hfin]
    cases lam ⟨i, hi⟩ <;> cases g ⟨i, hi⟩ <;> cases lam ⟨(i + 1) % N, Nat.mod_lt _ hN⟩ <;> rfl
  rw [heq, signProd_mul, signProd_telescope]
  have h0N : fL 0 = fL N := by
    simp only [fL, Nat.zero_mod, Nat.mod_self]
  rw [h0N, sign_mul_self, sign_pos_mul]

/-- A global nowhere-zero untwisted section s : Fin N -> Z_2 satisfies s_{i+1} = g_i * s_i. -/
def IsGlobalSection {N : Nat} (hN : N > 0) (g : Z2Bundle N) (s : Fin N → Sign) : Prop :=
  ∀ i : Fin N, s ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ = g i * s i

/-- Fundamental Topological Obstruction Theorem on RP^1:
    For ALL N > 0 and ALL discrete Z_2 bundles g, a global untwisted section exists
    IF AND ONLY IF the First Stiefel-Whitney holonomy w_1(g) = +1 (orientable)! -/
theorem mobius_section_iff_trivial_holonomy {N : Nat} (hN : N > 0) (g : Z2Bundle N) :
    (∃ s : Fin N → Sign, IsGlobalSection hN g s) ↔ holonomy g = .pos := by
  constructor
  · rintro ⟨s, hs⟩
    have hinv := w1_gauge_invariant hN s g
    have htriv : ∀ i : Fin N, gaugeAct hN s g i = .pos := by
      intro i
      unfold gaugeAct
      rw [hs i]
      cases s i <;> cases g i <;> rfl
    have hprod_pos : holonomy (gaugeAct hN s g) = .pos := by
      unfold holonomy
      rw [signProd_congr N _ (fun _ => .pos) (fun i hi => by simp [dite_eq_left hi, htriv])]
      exact signProd_all_pos N
    rw [← hinv, hprod_pos]
  · intro hhol
    let fG : Nat → Sign := fun i => if h : i < N then g ⟨i, h⟩ else .pos
    let s : Fin N → Sign := fun k => signProd k.val fG
    refine ⟨s, ?_⟩
    intro ⟨i, hi⟩
    by_cases hlast : i + 1 < N
    · have hfin : (⟨(i + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨i + 1, hlast⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hfin]
      simp only [s, signProd, fG, dite_eq_left hi]
      exact sign_mul_comm _ _
    · have heqN : i + 1 = N := by omega
      have hfin : (⟨(i + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨0, hN⟩ :=
        Fin.ext (by dsimp; rw [heqN, Nat.mod_self])
      rw [hfin]
      have hstep : signProd N fG = signProd i fG * fG i := by
        have h' : signProd (i + 1) fG = signProd i fG * fG i := rfl
        rw [heqN] at h'
        exact h'
      have hfgi : fG i = g ⟨i, hi⟩ := by simp [fG, dite_eq_left hi]
      rw [hfgi] at hstep
      have hNpos : signProd N fG = .pos := hhol
      rw [hstep] at hNpos
      simp only [s, signProd]
      rw [sign_mul_comm (g ⟨i, hi⟩) (signProd i fG), hNpos]

/-- Spinorial Double Cover of any Z_2 bundle: traversing the 0 <-> infinity loop twice
    (2*N charts) ALWAYS trivializes holonomy: w_1(doubleCover g) = (w_1(g))^2 = +1! -/
def doubleCover {N : Nat} (hN : N > 0) (g : Z2Bundle N) : Z2Bundle (2 * N) :=
  fun i => g ⟨i.val % N, Nat.mod_lt _ hN⟩

theorem signProd_add (a b : Nat) (f : Nat → Sign) :
    signProd (a + b) f = signProd a f * signProd b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, signProd, sign_mul_pos]
  | succ k ih =>
    rw [← Nat.add_assoc, signProd, ih, signProd, sign_mul_assoc]

theorem doubleCover_trivializes {N : Nat} (hN : N > 0) (g : Z2Bundle N) :
    holonomy (doubleCover hN g) = .pos := by
  unfold holonomy doubleCover
  let fMod : Nat → Sign := fun i => g ⟨i % N, Nat.mod_lt _ hN⟩
  have hstrip : signProd (2 * N) (fun i => if h : i < 2 * N then g ⟨i % N, Nat.mod_lt _ hN⟩ else .pos) =
                signProd (2 * N) fMod := by
    apply signProd_congr; intro i hi; simp [dite_eq_left hi, fMod]
  rw [hstrip]
  have h2N : 2 * N = N + N := by omega
  rw [h2N, signProd_add]
  have hleft : signProd N fMod = holonomy g := by
    unfold holonomy; apply signProd_congr; intro i hi
    have hfin : (⟨i % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    simp [fMod, dite_eq_left hi, hfin]
  have hright : signProd N (fun i => fMod (N + i)) = holonomy g := by
    unfold holonomy; apply signProd_congr; intro i hi
    have hfin : (⟨(N + i) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨i, hi⟩ :=
      Fin.ext (by dsimp; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi])
    simp only [fMod, dite_eq_left hi, hfin]
  rw [hleft, hright, sign_mul_self]

theorem doubleCover_has_global_section {N : Nat} (hN : N > 0) (g : Z2Bundle N) :
    ∃ s : Fin (2 * N) → Sign, IsGlobalSection (by omega : 2 * N > 0) (doubleCover hN g) s :=
  (mobius_section_iff_trivial_holonomy (by omega : 2 * N > 0) (doubleCover hN g)).mpr
    (doubleCover_trivializes hN g)

end DASMobius
