import Transfer
import Mathlib.Analysis.Subadditive

open scoped ComplexConjugate
open Filter Topology Complex
noncomputable section
namespace Fourth

abbrev Site := ℤ × ℤ
def turn (p : Site) : Site := (-p.2,p.1)
def plus (m : ℕ) (p : Site) : Site := m • p + turn p
def minus (m : ℕ) (p : Site) : Site := m • p - turn p
def tree (m : ℕ) (d : List Site → ℝ) : ℕ → List Site → ℝ
  | 0, l => d l
  | n+1, l => tree m d n (l.map (plus m)) + tree m d n (l.map (minus m))

def embed (x : Site) : ℂ := (x.1:ℂ) + (x.2:ℂ) * I
def readSite (x : ℂ) : Site := (⌊x.re⌋,⌊x.im⌋)

theorem emb0 : embed 0 = 0 := by simp [embed]
theorem emb1 : embed (1,0) = 1 := by simp [embed]
theorem read_emb (x : Site) : readSite (embed x) = x := by simp [readSite,embed]
theorem emb_read {x : ℂ} (h : Grid x) : embed (readSite x) = x := h.fix
theorem emb_grd (x : Site) : Grid (embed x) :=
  ⟨⟨x.1,by simp [embed]⟩,⟨x.2,by simp [embed]⟩⟩

theorem emb_sub (x y : Site) : embed (x-y) = embed x - embed y := by
  simp [embed]; ring

theorem emb_nsmul (x : Site) (n : ℕ) : embed (n • x) = n • embed x := by
  simp [embed,nsmul_eq_mul]; ring

theorem emb_plus (m : ℕ) (x : Site) : embed (plus m x) = step m * embed x := by
  simp [embed,plus,turn,step,nsmul_eq_mul]
  linear_combination -(x.2:ℂ) * Complex.I_sq

theorem emb_minus (m : ℕ) (x : Site) : embed (minus m x) = conj (step m) * embed x := by
  simp [embed,minus,turn,step,nsmul_eq_mul]
  linear_combination (x.2:ℂ) * Complex.I_sq

def liftFee (d : List Site → ℝ) (xs : List ℂ) : ℝ := d (xs.map readSite)

variable {d : List Site → ℝ}

theorem tree_eq (m n : ℕ) (xs : List Site) :
    tree m d n xs = evolve (step m) (liftFee d) n (xs.map embed) := by
  induction n generalizing xs with
  | zero =>
    have hh : readSite ∘ embed = id := funext read_emb
    simp [tree,evolve,liftFee,List.map_map,hh]
  | succ n ih =>
    have hp : embed ∘ plus m = (step m * ·) ∘ embed := funext (emb_plus m)
    have hn : embed ∘ minus m = (conj (step m) * ·) ∘ embed := funext (emb_minus m)
    simp only [tree,evolve,ih,List.map_map,hp,hn]

structure Admissible (d : List Site → ℝ) : Prop where
  fee : IsFee d
  inv : ∀ x y, d [x,y] = d [x-y,0]
  growth : ∃ v : Site, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun k : ℕ => d [k • v,0] / k) atTop (𝓝 c)

theorem Admissible.seed (hd : Admissible d) : Seed (liftFee d) := by
  refine ⟨hd.fee.pull readSite, ?_, ?_⟩
  · intro x y hx hy
    have hh : readSite (x-y) = readSite x - readSite y := by
      apply Function.LeftInverse.injective (show Function.LeftInverse readSite embed from read_emb)
      rw [emb_read (hx.sub hy), emb_sub, emb_read hx, emb_read hy]
    have h0 : readSite 0 = 0 := by rw [← emb0, read_emb]
    simp only [liftFee,List.map_cons,List.map_nil,hh,h0]
    exact hd.inv _ _
  · obtain ⟨v,c,hc,lim⟩ := hd.growth
    have sa : Subadditive (fun n : ℕ => d [n • v,0]) := by
      intro n k
      have h := hd.fee.tri (n • v + k • v) (k • v) 0
      rw [hd.inv _ (k • v), add_sub_cancel_right] at h
      simpa only [add_smul] using h
    have hb : BddBelow (Set.range (fun n : ℕ => d [n • v,0] / n)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨n,rfl⟩
      exact div_nonneg (hd.fee.nn _) (Nat.cast_nonneg _)
    have hh := tendsto_nhds_unique lim (sa.tendsto_lim hb)
    refine ⟨embed v,emb_grd _,c,hc,fun n => ?_⟩
    have h0 : readSite 0 = 0 := by rw [← emb0, read_emb]
    simp only [liftFee,List.map_cons,List.map_nil,← emb_nsmul,read_emb,h0]
    by_cases hn : n = 0
    · subst n; simp [hd.fee.diag]
    rw [mul_comm, hh]
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (sa.lim_le_div hb hn)

def reference : List Site := [(1,0),0]
theorem refmap : reference.map embed = [1,0] := by simp [reference,emb1,emb0]

theorem integer_limit {m : ℕ} (hm : 2 ≤ m) (hd : Admissible d) :
    (∀ᶠ n in atTop, 0 < tree m d n reference) ∧
    ∀ xs : List Site, Tendsto (fun n => tree m d n xs / tree m d n reference)
      atTop (𝓝 (hullHalfPerim (xs.map embed))) := by
  constructor
  · simp only [tree_eq,refmap]
    exact positive_eventually hm hd.seed
  · intro xs
    simp only [tree_eq,refmap]
    exact grid_limit hm hd.seed _ (by
      intro z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      exact emb_grd x)

end Fourth
