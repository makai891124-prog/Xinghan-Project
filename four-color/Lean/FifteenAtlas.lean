import FifteenSeries

/-!
把若干个在同一张网的端口上校准过的亮暗读数合成地址。
若两条指定边的地址不同，选一位就得到新线性因子的零次证书。
-/

namespace Xinghan.Marked
open Q
variable {S E T : Type}

def address (frames : List T) (f : T → E → Bool) (e : E) :=
  frames.map fun u => f u e

theorem different_lamp {frames : List T} {f : T → E → Bool} {u v : E}
    (h : address frames f u ≠ address frames f v) :
    ∃ t ∈ frames, f t u ≠ f t v := by
  apply Classical.byContradiction
  intro no
  apply h
  apply List.map_inj_left.mpr
  intro x m
  exact Classical.byContradiction fun g => no ⟨x,m,g⟩

theorem code_distinct {A : Type} {code : Nat → A} {n : Nat}
    (h : ((List.range n).map code).Nodup) {i j : Nat} (a : i < n) (b : j < n) (c : i ≠ j) :
    code i ≠ code j := by
  have x : i < ((List.range n).map code).length := by simpa using a
  have y : j < ((List.range n).map code).length := by simpa using b
  have t := (List.Nodup.getElem_inj h (hi:=x) (hj:=y)).mp
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range] at t
  exact fun k => c (t k)

variable [DecidableEq S]

def portResult (s : List S) (ls : List (List S)) (d : S → Nat)
    (fs : List (Star E)) (f : E → List S) (u v : E) :=
  LiveFilm s ((f u ++ f v)::ls) d ∧ ∃ c, Proper fs c ∧ c u ≠ c v

theorem realize_port {s : List S} {ls : List (List S)} {d : S → Nat}
    {fs : List (Star E)} {f : E → List S} {u v : E}
    (k : fits fs f ls = true) (u0 : u ∈ edges fs) (v0 : v ∈ edges fs)
    (h : LiveFilm s ((f u ++ f v)::ls) d) :
    portResult s ls d fs f u v := by
  obtain ⟨c,y⟩ := nonzero_gates _ _ _ (show doubled s ((f u ++ f v)::ls) d ≠ 0 by
    rw [h.2.2.2]; exact one_nz)
  rw [gates,wire_join] at y
  have live : gates ls c ≠ 0 := by intro z; apply y; rw [z,mul0]
  refine ⟨h,_,fits_proper k live,?_⟩
  intro j
  have same : ∀ x y : Q, unpack x = unpack y → x ≠ 0 → y ≠ 0 → x = y :=
    fun x y z a b => (exp_unpack a).symm.trans ((congrArg exp z).trans (exp_unpack b))
  change unpack (wire (f u) c) = unpack (wire (f v) c) at j
  have aux (e : E) (m : e ∈ edges fs) : wire (f e) c ≠ 0 := by
    have g : ∀ w ∈ fs, usable ls (f w.1) = true ∧ usable ls (f w.2.1) = true ∧
        usable ls (f w.2.2) = true := by
      intro w b
      have q := List.all_eq_true.mp k w b
      simp only [Bool.and_eq_true] at q
      exact ⟨q.1.1.1,q.1.1.2,q.1.2⟩
    clear j y h k u0 v0
    induction fs with
    | nil => cases m
    | cons w fs ih =>
      obtain ⟨a,b,c⟩ := w
      obtain ⟨i,j,z⟩ := g _ List.mem_cons_self
      simp only [edges,List.mem_cons] at m
      rcases m with rfl|rfl|rfl|p
      · exact usable_live live i
      · exact usable_live live j
      · exact usable_live live z
      exact ih p (fun w y => g w (List.mem_cons_of_mem _ y))
  apply y
  rw [same _ _ j (aux u u0) (aux v v0),doubleQ,zero_mul]

theorem bright_port {s : List S} {ls : List (List S)} {d : S → Nat} {i : S}
    {fs : List (Star E)} {f : E → List S} {u v : E}
    (k : fits fs f ls = true) (u0 : u ∈ edges fs) (v0 : v ∈ edges fs)
    (hu : ∀ j ∈ f u, j ∈ s) (hv : ∀ j ∈ f v, j ∈ s)
    (m : i ∈ s) (g : LiveFilm s ls (raiseAt i d))
    (h : pulseMask s ls d f u ≠ pulseMask s ls d f v) : portResult s ls d fs f u v := by
  apply realize_port k u0 v0
  apply (zip_criterion m g hu hv).mpr
  intro e
  apply h
  rw [pulseMask,pulseMask,e]

end Xinghan.Marked
