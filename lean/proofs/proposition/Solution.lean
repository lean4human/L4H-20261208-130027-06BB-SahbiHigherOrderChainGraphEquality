import Target
import Mathlib.Data.Finset.Max

open SahbiChainStars

private theorem degree_mono {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V}
    (h : T ⊆ S) (x : V) :
    selectedDegree G T x ≤ selectedDegree G S x :=
  Finset.card_le_card (Finset.filter_subset_filter (G.Adj x) h)

private theorem degree_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {x : V}
    (hx : x ∉ S) (v : V) :
    selectedDegree G (insert x S) v =
      selectedDegree G S v + if G.Adj v x then 1 else 0 := by
  unfold selectedDegree
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)
  · simp

private theorem degree_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a : V}
    (ha : a ∈ S) (v : V) :
    selectedDegree G S v =
      selectedDegree G (S.erase a) v + if G.Adj v a then 1 else 0 := by
  have h := degree_insert (G := G) (Finset.notMem_erase a S) v
  rwa [Finset.insert_erase ha] at h

private theorem degree_erase_same {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a x : V}
    (ha : a ∈ S) (h : ¬ G.Adj x a) :
    selectedDegree G (S.erase a) x = selectedDegree G S x := by
  rw [degree_erase ha x, ite_eq_right h, Nat.add_zero]

private theorem covered_has_neighbor {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ} {x : V}
    (hk : 0 < k) (h : Covered G k S x) :
    ∃ v ∈ S, G.Adj x v := by
  rcases h with h | ⟨v, hv, hxv, _⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk h)
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  · exact ⟨v, hv, hxv⟩

private theorem independent_insert_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ} {x : V}
    (hS : IsKIndependent G k S) (hx : x ∉ S) :
    IsKIndependent G k (insert x S) ↔ ¬ Covered G k S x := by
  constructor
  · intro h hcover
    rcases hcover with hcenter | ⟨u, hu, hxu, hleaf⟩
    · have hd := h x (Finset.mem_insert_self x S)
      rw [degree_insert hx, ite_eq_right (G.irrefl (v := x)), Nat.add_zero] at hd
      exact (Nat.not_le_of_gt hd) hcenter
    · have hd := h u (Finset.mem_insert_of_mem hu)
      rw [degree_insert hx, ite_eq_left (G.adj_symm hxu)] at hd
      exact (Nat.not_le_of_gt hd) hleaf
  · intro h v hv
    rw [degree_insert hx]
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · rw [ite_eq_right (G.irrefl (v := v)), Nat.add_zero]
      exact Nat.lt_of_not_ge fun hh => h (Or.inl hh)
    · by_cases hvx : G.Adj v x
      · rw [ite_eq_left hvx]
        exact Nat.lt_of_not_ge fun hh => h (Or.inr ⟨v, hvS, G.adj_symm hvx, hh⟩)
      · simpa [hvx] using hS v hvS

private theorem maximal_independent_minimal {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ}
    (hS : IsKIndependent G k S)
    (hmax : ∀ x, x ∉ S → ¬ IsKIndependent G k (insert x S)) :
    IsMinimalStarForming G k S := by
  refine ⟨?_, ?_⟩
  · intro x hx
    by_contra hmiss
    exact hmax x hx ((independent_insert_iff hS hx).mpr hmiss)
  · intro T hT hform
    obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hT
    have hsub : insert x T ⊆ S := Finset.insert_subset hxS hT.le
    have hI : IsKIndependent G k (insert x T) :=
      fun v hv => lt_of_le_of_lt (degree_mono hsub v) (hS v (hsub hv))
    have hIT : IsKIndependent G k T :=
      fun v hv => lt_of_le_of_lt (degree_mono hT.le v) (hS v (hT.le hv))
    exact (independent_insert_iff hIT hxT).mp hI (hform x hxT)

private theorem beta_le_SF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    beta G k ≤ SF G k := by
  classical
  let choices := Finset.univ.powerset.filter (IsKIndependent G k)
  have hnonempty : choices.Nonempty := ⟨∅, by simp [choices, IsKIndependent]⟩
  obtain ⟨I, hI, hcard⟩ := Finset.exists_mem_eq_sup choices hnonempty Finset.card
  change beta G k = I.card at hcard
  have hi := (Finset.mem_filter.mp hI).2
  have hm := maximal_independent_minimal hi (by
    intro x hx hind
    have hbound : (insert x I).card ≤ beta G k :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨by simp, hind⟩)
    rw [Finset.card_insert_of_notMem hx, hcard] at hbound
    omega)
  rw [hcard]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨by simp, hm⟩)

private theorem same_side_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Nesting on one side forces nesting on the opposite side. -/
private theorem nested_both {V : Type*} {G : SimpleGraph V}
    (side : V → Bool)
    (hcross : ∀ ⦃a b⦄, G.Adj a b → side a ≠ side b)
    (hnested : ∀ a b, side a = false → side b = false →
      G.neighborSet a ⊆ G.neighborSet b ∨ G.neighborSet b ⊆ G.neighborSet a)
    {a b : V} (hab : side a = side b) :
    G.neighborSet a ⊆ G.neighborSet b ∨ G.neighborSet b ⊆ G.neighborSet a := by
  by_cases ha : side a = false
  · exact hnested a b ha (hab ▸ ha)
  · by_contra! hn
    obtain ⟨p, hp, hbp⟩ := Set.not_subset.mp hn.1
    obtain ⟨q, hq, haq⟩ := Set.not_subset.mp hn.2
    have hp' : side p = false := by
      have hne := hcross ((G.mem_neighborSet a p).mp hp)
      cases hc : side p <;> cases hd : side a <;> simp_all
    have hq' : side q = false := by
      have hne := hcross ((G.mem_neighborSet b q).mp hq)
      rw [← hab] at hne
      cases hc : side q <;> cases hd : side a <;> simp_all
    rcases hnested p q hp' hq' with hpq | hqp
    · exact haq (G.adj_symm (hpq (G.adj_symm hp)))
    · exact hbp (G.adj_symm (hqp (G.adj_symm hq)))

/-- On each occupied side, some selected vertex contains every selected
vertex's neighborhood on that side. -/
private theorem strongest {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a : V}
    (side : V → Bool)
    (hnested : ∀ ⦃a b⦄, side a = side b →
      G.neighborSet a ⊆ G.neighborSet b ∨ G.neighborSet b ⊆ G.neighborSet a)
    (ha : a ∈ S) :
    ∃ r ∈ S, side r = side a ∧
      ∀ x ∈ S, side x = side a → G.neighborSet x ⊆ G.neighborSet r := by
  let candidates := S.filter (fun x => side x = side a)
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image candidates
    (selectedDegree G Finset.univ) ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  rcases Finset.mem_filter.mp hr with ⟨hrS, hra⟩
  refine ⟨r, hrS, hra, fun x hx hxa => ?_⟩
  rcases hnested (hxa.trans hra.symm) with hxr | hrx
  · exact hxr
  · have hsub : Finset.univ.filter (G.Adj r) ⊆ Finset.univ.filter (G.Adj x) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrx (Finset.mem_filter.mp hv).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (hmax x (Finset.mem_filter.mpr ⟨hx, hxa⟩))
    intro v hv
    exact (Finset.mem_filter.mp
      (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩ : v ∈ Finset.univ.filter (G.Adj r))).2

private theorem degree_le_of_nesting {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V}
    {u v : V}
    (h : G.neighborSet u ⊆ G.neighborSet v) :
    selectedDegree G S u ≤ selectedDegree G S v :=
  Finset.card_le_card fun _ hw =>
    let ⟨hwS, huw⟩ := Finset.mem_filter.mp hw
    Finset.mem_filter.mpr ⟨hwS, h huw⟩

/-- A minimal selection in a chain graph contains at most one vertex
with selected degree at least k. -/
private theorem unique_high {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k : ℕ} {a : V}
    (hk : 2 ≤ k) (hG : IsChain G)
    (hS : IsMinimalStarForming G k S) (ha : a ∈ S)
    (haHigh : k ≤ selectedDegree G S a) :
    ∃ r ∈ S, ∀ x ∈ S, x ≠ r → selectedDegree G S x < k := by
  obtain ⟨side, hcross, hnested⟩ := hG
  have hn := fun ⦃u v : V⦄ => nested_both side hcross hnested (a := u) (b := v)
  obtain ⟨r, hr, hra, hrMax⟩ := strongest side hn ha
  have hrHigh := le_trans haHigh (degree_le_of_nesting (hrMax a ha rfl))
  obtain ⟨b, hb, hrb⟩ := covered_has_neighbor (by omega : 0 < k)
    (Or.inl hrHigh : Covered G k S r)
  obtain ⟨c, hc, hcb, hcMax⟩ := strongest side hn hb
  have hbr : side b ≠ side r := (hcross hrb).symm
  have hcr : side c ≠ side r := hcb ▸ hbr
  have hr_adj {v : V} (hvr : side v ≠ side r) (h : ∃ u ∈ S, G.Adj v u) :
      G.Adj v r := by
    obtain ⟨u, hu, hvu⟩ := h
    have hur := same_side_of_ne (hcross hvu).symm hvr.symm
    exact G.adj_symm (hrMax u hu (hur.trans hra) (G.adj_symm hvu))
  have hc_adj {v : V} (hvr : side v = side r) (h : ∃ u ∈ S, G.Adj v u) :
      G.Adj v c := by
    obtain ⟨u, hu, hvu⟩ := h
    have hur : side u ≠ side r := hvr ▸ (hcross hvu).symm
    exact G.adj_symm (hcMax u hu (same_side_of_ne hur hbr) (G.adj_symm hvu))
  have hNeighbor {v : V} (hv : v ∉ S) : ∃ u ∈ S, G.Adj v u :=
    covered_has_neighbor (by omega : 0 < k) (hS.1 v hv)
  -- If c can cover as a leaf center, another selected neighbor of r is redundant.
  have hcLow : selectedDegree G S c + 1 < k := by
    by_contra! hcEnough
    have htwo : 1 < (S.filter (G.Adj r)).card := by
      change 1 < selectedDegree G S r
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp htwo
    have hex : ∃ t ∈ S.filter (G.Adj r), t ≠ c := by
      by_cases huc : u = c
      · exact ⟨w, hw, fun hwc => huw (huc.trans hwc.symm)⟩
      · exact ⟨u, hu, huc⟩
    obtain ⟨t, ht, htc⟩ := hex
    obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp ht
    have htr : side t ≠ side r := (hcross hrt).symm
    have hct : ¬ G.Adj c t :=
      fun h => hcross h (same_side_of_ne hcr htr)
    have hcErase := degree_erase_same htS hct
    have hrErase := degree_erase (G := G) htS r
    rw [ite_eq_left hrt] at hrErase
    apply hS.2 (S.erase t) (Finset.erase_ssubset htS)
    intro v hv
    have hvr_ne : r ≠ t := fun h => htr (h ▸ rfl)
    have hrMem := Finset.mem_erase.mpr ⟨hvr_ne, hr⟩
    by_cases hvS : v ∈ S
    · have hvt : v = t := by simpa [Finset.mem_erase, hvS] using hv
      subst v
      exact Or.inr ⟨r, hrMem, G.adj_symm hrt, by omega⟩
    · by_cases hvr : side v = side r
      · exact Or.inr ⟨c, Finset.mem_erase.mpr ⟨htc.symm, hc⟩,
          hc_adj hvr (hNeighbor hvS), by omega⟩
      · exact Or.inr ⟨r, hrMem, hr_adj hvr (hNeighbor hvS), by omega⟩
  -- With the opposite side below the leaf threshold, another high vertex is redundant.
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  by_contra! hxHigh
  have hxrSide : side x = side r := by
    by_contra hxOther
    have hxc := degree_le_of_nesting (S := S) (hcMax x hx (same_side_of_ne hxOther hbr))
    omega
  apply hS.2 (S.erase x) (Finset.erase_ssubset hx)
  intro v hv
  by_cases hvS : v ∈ S
  · have hvx : v = x := by simpa [Finset.mem_erase, hvS] using hv
    subst v
    exact Or.inl (by
      rwa [degree_erase_same hx G.irrefl])
  · by_cases hvr : side v = side r
    · have hvDegree : k ≤ selectedDegree G S v := by
        rcases hS.1 v hvS with hvDegree | ⟨u, hu, hvu, huEnough⟩
        · exact hvDegree
        · have hur : side u ≠ side r := hvr ▸ (hcross hvu).symm
          have huc := degree_le_of_nesting (S := S) (hcMax u hu (same_side_of_ne hur hbr))
          omega
      exact Or.inl (by
        rwa [degree_erase_same hx (fun h => hcross h (hvr.trans hxrSide.symm))])
    · have hrStay := degree_erase_same (G := G) hx
        (x := r) (fun h => hcross h hxrSide.symm)
      exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hxr.symm, hr⟩,
        hr_adj hvr (hNeighbor hvS), by omega⟩

private theorem exchange {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k : ℕ}
    (hk : 2 ≤ k) (hG : IsChain G)
    (hS : IsMinimalStarForming G k S) :
    ∃ I : Finset V, IsKIndependent G k I ∧ I.card = S.card := by
  classical
  by_cases hI : IsKIndependent G k S
  · exact ⟨S, hI, rfl⟩
  · unfold IsKIndependent at hI
    push Not at hI
    obtain ⟨a, ha, haHigh⟩ := hI
    obtain ⟨r, hr, hrOnly⟩ := unique_high hk hG hS ha haHigh
    have hErase : IsKIndependent G k (S.erase r) :=
      fun v hv => lt_of_le_of_lt (degree_mono (Finset.erase_subset r S) v)
        (hrOnly v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1)
    have hFail := hS.2 (S.erase r) (Finset.erase_ssubset hr)
    unfold IsStarForming at hFail
    push Not at hFail
    obtain ⟨z, hz, hMiss⟩ := hFail
    refine ⟨insert z (S.erase r), (independent_insert_iff hErase hz).mpr hMiss, ?_⟩
    rw [Finset.card_insert_of_notMem hz, Finset.card_erase_add_one hr]

private theorem chain_equality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (hG : IsChain G) : beta G k = SF G k := by
  classical
  refine le_antisymm (beta_le_SF G k) ?_
  apply Finset.sup_le
  intro S hS
  obtain ⟨I, hI, hcard⟩ := exchange hk hG (Finset.mem_filter.mp hS).2
  rw [← hcard]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨by simp, hI⟩)

theorem wishpool_solution : wishpool_target_prop := by
  intro n G _ k hk hG
  exact chain_equality G k (by omega) hG
