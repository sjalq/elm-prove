const prover = self.Elm.Prover.Main.init({ flags: null });
prover.ports.response.subscribe(report => self.postMessage(report));
self.onmessage = event => prover.ports.request.send(event.data);

