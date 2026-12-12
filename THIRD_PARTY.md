# Third-party components

CJR− is pinned by `lake-manifest.json` to `danghica/cjr-minus` commit
`31fd8f0f46fc6dcfa742f5c2b69654c12bb6f997`; see that repository for its license.
Mathlib and its dependencies are used for Lean proofs and build tooling only.

The rotation-system triangulation and integer shift layout in
`Sprouts/Cjr/Layout.lean` were informed by NetworkX's planar drawing implementation:
https://networkx.org/documentation/stable/_modules/networkx/algorithms/planar_drawing.html
https://networkx.org/documentation/stable/_modules/networkx/algorithms/planarity.html

The placement method is Chrobak and Payne's *A Linear-time Algorithm for Drawing
a Planar Graph on a Grid* (1989). This project implements it in CJR; it does not
import NetworkX or Python at runtime. The following NetworkX notice is retained:

Copyright (C) 2004-2026, NetworkX Developers.

All rights reserved.

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.
3. Neither the name of the NetworkX Developers nor the names of its contributors
   may be used to endorse or promote products derived from this software without
   specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

The Docker image includes the Cangjie 1.0.5 runtime and its license/notices under
`/opt/cangjie`. SQLite and operating-system libraries retain their distributions'
licenses. Sprouts was invented by John Conway and Michael Paterson.
