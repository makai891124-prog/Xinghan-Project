import PeakDescent

namespace Xinghan.PeakDescent
open PrimeStep Peak

/-- The last child comes from the prime 3. The other child is outside
the small pinned region. -/
structure EndFork (r u v : ℕ) : Prop where
  left : Ray r u
  right : Ray r v
  large : 6 ≤ u
  order : u < v
  last : v+3 = r

private theorem nmod {n : ℕ} (hn : n.Prime) (hg : 3 < n) : n%3 ≠ 0 := by
  intro h
  have := hn.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem linked_color {u t : ℕ} (h : Linked u t) :
    tone u ≠ tone t ↔ u=t+3 ∨ t=u+3 := by
  rcases h with h|h
  · have := h.1
    rw [toneChange (by omega) ((ray_iff (by omega)).mp h)]
    omega
  · have := h.1
    rw [ne_comm,toneChange (by omega) ((ray_iff (by omega)).mp h)]
    omega

theorem EndFork.unique {r u v t : ℕ} (h : EndFork r u v)
    (ht : t < r) (a : Linked u t) (b : Linked v t) : t+6 = r := by
  have hv := h.last
  have hu := h.large
  have hl := h.order
  have hg : 2 < r := by omega
  have e : tone r = tone u := not_ne_iff.mp
    (mt (toneChange hg ((ray_iff hg).mp h.left)).mp (by omega))
  have d : tone r ≠ tone v := (toneChange hg ((ray_iff hg).mp h.right)).mpr hv.symm
  have p := nmod h.right.2.1 (by omega)
  have hmod : r%3 ≠ 0 := by omega
  have f := h.left.2.1.eq_two_or_odd.resolve_left (by omega)
  have hm : u%3 = 0 := by
    by_contra g
    simp only [tone,hmod,g,ite_false] at e
    omega
  have eu : tone u = tone t := by
    by_contra g
    have pq : (u+t).Prime := by
      rcases a with a|a
      · exact a.2.1
      · rw [Nat.add_comm]
        exact a.2.1
    have hq := nmod pq (by omega)
    rcases (linked_color a).mp g with h|h <;> omega
  have dv : tone v ≠ tone t := by
    rw [← eu,← e]
    exact d.symm
  rcases (linked_color b).mp dv with h|h <;> omega

/-- A full test for two-edge detours. All three extra primality tests
must hold, and the only possible intermediate vertex is r-6. -/
theorem EndFork.detour {r u v : ℕ} (h : EndFork r u v) :
    (∃ t < r, Linked u t ∧ Linked v t) ↔
      u+9 ≤ r ∧ (2*r-9).Prime ∧ (r+u-6).Prime ∧ (r-u-6).Prime := by
  have hv := h.last
  have hl := h.order
  constructor
  · rintro ⟨t,ht,a,b⟩
    have eq := h.unique ht a b
    have p := a.resolve_left (fun g => by have := g.1; omega)
    have q := b.resolve_right (fun g => by have := g.1; omega)
    have := p.1
    rw [show 2*r-9=v+t by omega,show r+u-6=t+u by omega,show r-u-6=t-u by omega]
    exact ⟨by omega,q.2.1,p.2.1,p.2.2⟩
  · rintro ⟨g,p,q,d⟩
    refine ⟨r-6,by omega,Or.inr ⟨by omega,?_,?_⟩, Or.inl ⟨by omega,?_,?_⟩⟩
    · rwa [show r-6+u=r+u-6 by omega]
    · rwa [show r-6-u=r-u-6 by omega]
    · rwa [show v+(r-6)=2*r-9 by omega]
    · rw [show v-(r-6)=3 by omega]
      decide

theorem EndFork.short {r u v : ℕ} (h : EndFork r u v)
    (hs : r-u=5 ∨ r-u=7) : ¬∃ t < r, Linked u t ∧ Linked v t := by
  rw [h.detour]
  omega

/-- The two-edge test can fail in the true graph even when downwards
confluence of the specified pair is explicit. -/
theorem short_fork :
    EndFork 11 6 8 ∧ (¬∃ t < 11, Linked 6 t ∧ Linked 8 t) ∧ Ground 6 ∧ Ground 8 := by
  have h : EndFork 11 6 8 := by
    constructor <;> norm_num [Ray]
  have f : Fall 8 5 := (ray_iff (by decide : 2 < 8)).mp (by norm_num [Ray])
  have p : Fall 5 0 := (ray_iff (by decide : 2 < 5)).mp (by norm_num [Ray])
  exact ⟨h,h.short (by decide),.cons ((missingEdge _).mpr rfl) (baseGround (by decide)),
    .cons f (.cons p (.stop 0))⟩

theorem detour_example :
    EndFork 20 9 17 ∧ (∀ t < 20, Linked 9 t ∧ Linked 17 t ↔ t = 14) := by
  have h : EndFork 20 9 17 := by
    constructor <;> norm_num [Ray]
  refine ⟨h,fun t ht => ⟨fun e => ?_,?_⟩⟩
  · have := h.unique ht e.1 e.2
    omega
  · rintro rfl
    norm_num [Linked,Ray]

end Xinghan.PeakDescent
